module
public import Bernoulli.LocalDeterminantLimit

/-! Uniform bounds on the finitely many local polynomial entries. Compact
polynomial continuity supplies constants independent of terminal endpoints. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous Complex Metric Set Filter
open scoped Topology
namespace CollisionTail

theorem rho_derivative_continuous (rate : ℕ → ℝ) (x n : ℕ) :
    Continuous (iteratedDeriv n (rho rate x)) := by
  have he : rho rate x = fun w => (rhoPolynomial rate x).eval w :=
    funext (fun w => (rhoPolynomial_eval rate x w).symm)
  rw [he, polynomial_iteratedDeriv]
  exact Polynomial.continuous _

theorem local_polynomial_bound (rate : ℕ → ℝ) (x : ℕ) (r B : ℝ) (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ (u : ℂ) (v : Fin (x + 1) → ℂ), ‖u‖ ≤ r →
      (∀ n, ‖v n‖ ≤ B) →
      ‖∑ n : Fin (x + 1), iteratedDeriv n.val (rho rate x) u / (n.val.factorial : ℂ) * v n‖ ≤ A := by
  let f (p : ℂ × (Fin (x + 1) → ℂ)) :=
    ∑ n : Fin (x + 1), iteratedDeriv n.val (rho rate x) p.1 / (n.val.factorial : ℂ) * p.2 n
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro n _
    exact (((rho_derivative_continuous rate x n.val).comp continuous_fst).div_const _).mul
      ((continuous_apply n).comp continuous_snd)
  obtain ⟨A, hA⟩ := ((isCompact_closedBall (0 : ℂ) r).prod
    (isCompact_closedBall (0 : Fin (x + 1) → ℂ) B)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|A| + 1, by positivity, fun u v hu hv => ?_⟩
  have hp : (u, v) ∈ closedBall (0 : ℂ) r ×ˢ closedBall (0 : Fin (x + 1) → ℂ) B := by
    constructor
    · simpa only [mem_closedBall_iff_norm, sub_zero] using hu
    · rw [mem_closedBall_iff_norm, sub_zero, pi_norm_le_iff_of_nonneg hB]
      exact hv
  exact (hA (u, v) hp).trans (by linarith [le_abs_self A])

theorem DecouplingModel.localEntry_uniform {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (P : CurvatureReplacementProperties M.scales M.phase) (x : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in atTop, ∀ m, M.scales.inWindow t m → ‖M.localEntry t x m‖ ≤ A := by
  obtain ⟨B, hB, _, hEta⟩ := M.scaledEta_uniform P x
  obtain ⟨K, Q, r, _, _, _, _, hS⟩ := M.saddle_properties
  obtain ⟨A, hA, hbound⟩ := local_polynomial_bound M.scales.spatial.rate x
    (M.scales.spatial.bounds.Rtwo / 4) B (zero_le_one.trans hB)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hEta, hS, (M.scales.sigma_tendsto M.mean_tendsto).eventually (eventually_ge_atTop 1)]
    with t hEta hS hσ m hm
  have hcert := hS m hm
  have hu : ‖Stationary.selectedZero (iteratedDeriv 1 (M.phase t m))‖ ≤ M.scales.spatial.bounds.Rtwo / 4 := by
    rw [hcert.real, Complex.norm_real, Real.norm_eq_abs]
    exact hcert.small.le
  have hv (n : Fin (x + 1)) : ‖M.eta t m n.val‖ ≤ B := by
    have hh := (hEta n.val (Nat.le_of_lt_succ n.isLt) m hm).1
    have hid : ‖M.scaledEta t m n.val‖ = M.scales.sigma t ^ n.val * ‖M.eta t m n.val‖ := by
      rw [scaledEta, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [hid] at hh
    have hs := mul_le_mul_of_nonneg_right (one_le_pow₀ hσ : 1 ≤ M.scales.sigma t ^ n.val) (norm_nonneg (M.eta t m n.val))
    linarith
  have hh := hbound _ (fun n => M.eta t m n.val) hu hv
  unfold localEntry
  rw [← Fin.sum_univ_eq_sum_range (fun n => iteratedDeriv n (rho M.scales.spatial.rate x)
    (Stationary.selectedZero (iteratedDeriv 1 (M.phase t m))) / (n.factorial : ℂ) * M.eta t m n) (x + 1)]
  exact hh

end CollisionTail
