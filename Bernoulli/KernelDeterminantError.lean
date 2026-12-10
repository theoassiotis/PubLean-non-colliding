module
public import Bernoulli.LocalEntryBounds

/-! Equation (108) transferred to the full N-particle determinant, with a
uniform complementary-contour error on the endpoint window. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous Complex Metric Set Filter
open scoped Topology
namespace CollisionTail

noncomputable def DecouplingModel.kernelRatio {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (t : T) (x m : ℕ) : ℂ :=
  (M.probability t x m : ℂ) / (M.probability t 0 m : ℂ)

noncomputable def DecouplingModel.contourError {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (t : T) : ℝ :=
  Real.exp (-decouplingExponent * M.scales.sigma t ^ (2 / 3 : ℝ))

theorem DecouplingModel.localEntry_error {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (x : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ m, M.scales.inWindow t m →
      ‖M.kernelRatio t x m - M.localEntry t x m‖ ≤ C * M.contourError t := by
  obtain ⟨K, θ, _, _, _, ht⟩ := M.decoupling_estimate
  obtain ⟨K', Q, r, _, _, _, _, hS⟩ := M.saddle_properties
  let C := |decouplingConstant M.scales.spatial K θ x| + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [ht, hS] with t ht hS m hm
  have hh := (ht m hm).2.2 x
  have hr := (hS m hm).real
  have he : ‖M.kernelRatio t x m - M.localEntry t x m‖ ≤
      decouplingConstant M.scales.spatial K θ x * M.contourError t := by
    simpa only [kernelRatio, localEntry, hr, contourError] using hh
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  dsimp [C]
  linarith [le_abs_self (decouplingConstant M.scales.spatial K θ x)]

theorem DecouplingModel.kernel_determinant_error {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (P : CurvatureReplacementProperties M.scales M.phase)
    {N : ℕ} (x : Fin N → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ y : Fin N → ℕ,
      (∀ i, M.scales.inWindow t (y i)) →
      ‖(Matrix.of fun i j => M.kernelRatio t (x i) (y j)).det -
        (Matrix.of fun i j => M.localEntry t (x i) (y j)).det‖ ≤ C * M.contourError t := by
  classical
  choose A hA hlocal using fun i : Fin N => M.localEntry_uniform P (x i)
  choose D hD herror using fun i : Fin N => M.localEntry_error (x i)
  let B := 1 + ∑ i, (A i + D i)
  let E := 1 + ∑ i, D i
  have hB : 1 ≤ B := by
    dsimp [B]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => add_nonneg (hA i).le (hD i).le))
  have hE : 0 < E := by
    dsimp [E]
    have hh := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hD i).le)
    linarith
  have hAi (i : Fin N) : A i + D i ≤ B := by
    have hh := Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) => add_nonneg (hA j).le (hD j).le) (Finset.mem_univ i)
    dsimp [B]
    linarith
  have hDi (i : Fin N) : D i ≤ E := by
    have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hD j).le) (Finset.mem_univ i)
    dsimp [E]
    linarith
  let C := (N.factorial : ℝ) * N * B ^ N * E + 1
  refine ⟨C, by dsimp [C]; have := zero_le_one.trans hB; positivity, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hlocal, Filter.eventually_all.mpr herror]
    with t hl he y hy
  have he₀ : 0 ≤ M.contourError t := (Real.exp_pos _).le
  have he₁ : M.contourError t ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr decouplingExponent_pos.le)
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hratio (i j : Fin N) : ‖M.kernelRatio t (x i) (y j)‖ ≤ B := by
    have hh : ‖M.kernelRatio t (x i) (y j)‖ ≤
        ‖M.kernelRatio t (x i) (y j) - M.localEntry t (x i) (y j)‖ + ‖M.localEntry t (x i) (y j)‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (M.kernelRatio t (x i) (y j) - M.localEntry t (x i) (y j)) (M.localEntry t (x i) (y j))
    have hp := mul_le_mul_of_nonneg_left he₁ (hD i).le
    exact hh.trans (by linarith [he i (y j) (hy j), hl i (y j) (hy j), hAi i])
  have hloc (i j : Fin N) : ‖M.localEntry t (x i) (y j)‖ ≤ B :=
    (hl i (y j) (hy j)).trans (by linarith [hAi i, hD i])
  have herr (i j : Fin N) : ‖M.kernelRatio t (x i) (y j) - M.localEntry t (x i) (y j)‖ ≤
      E * M.contourError t := (he i (y j) (hy j)).trans (mul_le_mul_of_nonneg_right (hDi i) he₀)
  have hh := norm_determinant_error (Matrix.of fun i j => M.kernelRatio t (x i) (y j))
    (Matrix.of fun i j => M.localEntry t (x i) (y j)) B (E * M.contourError t) hB
      (mul_nonneg hE.le he₀) hratio hloc herr
  exact hh.trans (by dsimp [C]; nlinarith only [he₀])

end CollisionTail
