module
public import Bernoulli.FiniteDeterminantAsymptotics
public import Bernoulli.StationaryMomentBound

/-! The local-contour determinant has h_N times the Vandermonde as its
uniform leading part, with a proved polynomial endpoint remainder. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous Filter Complex
open scoped Topology
namespace CollisionTail

noncomputable def DecouplingModel.localEntry {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (t : T) (x m : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (x + 1), iteratedDeriv n (rho M.scales.spatial.rate x)
    (Stationary.selectedZero (iteratedDeriv 1 (M.phase t m))) / (n.factorial : ℂ) * M.eta t m n

theorem DecouplingModel.local_determinant_limit {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (P : CurvatureReplacementProperties M.scales M.phase)
    {N : ℕ} (x : Fin N → ℕ) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ᶠ t in atTop,
      ∀ (y : Fin N → ℕ) (R : ℝ), (∀ i, M.scales.inWindow t (y i)) → 1 ≤ R →
      (∀ i, ‖stationaryShift M.scales M.phase t (y i)‖ ≤ R) →
      ‖(Matrix.of fun i j => M.localEntry t (x i) (y j)).det -
        (h M.scales.spatial.rate x : ℂ) *
          (Matrix.vandermonde (fun j => stationaryShift M.scales M.phase t (y j))).det *
            ((M.scales.sigma t)⁻¹ : ℂ) ^ collisionDegree N‖ ≤
        C * M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N * R ^ p := by
  classical
  let K := Finset.univ.sup x + N
  have hx (i : Fin N) : x i ≤ K := (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  have hN : N ≤ K + 1 := by dsimp [K]; omega
  obtain ⟨B, hB, hc, ht⟩ := M.scaledEta_uniform P K
  obtain ⟨C, hC, hbound⟩ := finite_normalized_expansion_error M.scales.spatial.rate x K hN
    gaussianCoefficient gaussianCoefficient_zero B hB hc
  refine ⟨C, K * (N + 1), hC, ?_⟩
  filter_upwards [ht, M.scales.sigma_pos_eventually M.mean_tendsto,
    M.scales.sigma_inv_le_sqrt_gamma_eventually M.mean_tendsto,
    M.scales.sqrt_gamma_le_psi M.mean_tendsto, M.scales.psiG_le_one M.mean_tendsto]
    with t ht hσ ha hψ hψ₁ y R hy hR hU
  let U : Fin N → ℂ := fun j => stationaryShift M.scales M.phase t (y j)
  let b : ℕ → Fin N → ℂ := fun n j => M.scaledEta t (y j) n
  have hb (n : ℕ) (hn : n ≤ K) (j : Fin N) := ht n hn (y j) (hy j)
  have heq : (Matrix.of fun i j => M.localEntry t (x i) (y j)).det =
      (N.factorial : ℂ)⁻¹ * ∑ n : Fin N → Fin (K + 1), ∑ k : Fin N → Fin (K + 1),
        normalizedTerm M.scales.spatial.rate x U b ((M.scales.sigma t)⁻¹ : ℂ)
          (fun i => (n i).val) (fun i => (k i).val) := by
    have hh := lemma_3_9_finite M.scales.spatial.rate x K hx
      (fun j => Stationary.selectedZero (iteratedDeriv 1 (M.phase t (y j))))
      (fun n j => M.eta t (y j) n) (M.scales.sigma t : ℂ) (Complex.ofReal_ne_zero.mpr hσ.ne')
    change (Matrix.of fun i j => M.localEntry t (x i) (y j)).det = _ at hh
    rw [hh]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro k _
    rw [normalizedTerm_eq _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hσ.ne')]
    rfl
  rw [heq]
  simpa only [Complex.ofReal_inv] using hbound U b R (M.scales.sigma t)⁻¹ (M.scales.psiG t) hR (inv_nonneg.mpr hσ.le)
    ((ha.trans hψ).trans hψ₁.2) (ha.trans hψ) hU (fun n hn j => (hb n hn j).1)
      (fun n hn j => (hb n hn j).2)

end CollisionTail
