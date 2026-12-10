module
public import Bernoulli.CharacteristicComparison

/-! The endpoint-window comparisons behind (204)--(209), with constants
uniform in the endpoint and with the terminal inverse factor included. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem StationaryProperties.shift_slope_error_eventually {T : Type}
    [SemilatticeSup T] [Nonempty T] {S : ScaleData T} {clock : T → ℝ} (F : PhaseFamily S clock)
    (P : PhaseProperties S F.phase) (V : StationaryProperties S F.phase)
    (hm : Tendsto S.mean atTop atTop) :
    ∃ CA A : ℝ, 0 < CA ∧ 0 < A ∧ ∀ᶠ t in atTop, ∀ m, S.inWindow t m →
      |(stationaryShift S F.phase t m).re - S.slope t m / S.sigma t| ≤
        4 * CA * |S.slope t m| ^ 2 / S.sigma t ^ 3 +
          2 * A * Real.sqrt (S.gamma t) * |S.slope t m| / S.sigma t := by
  obtain ⟨_, CA, _, _, hCA, ht⟩ := V
  obtain ⟨_, _, _, _, A, _, _, _, _, hA, _, _, _, hcompare⟩ := P.uniform_estimates
  refine ⟨CA, A, hCA, hA, ?_⟩
  filter_upwards [ht, hcompare, S.sigma_pos_eventually hm, S.curvature_positive_eventually hm]
    with t ht hcompare hσ hcurv m hmwin
  obtain ⟨u, hu⟩ := ht m hmwin
  have hc := hcompare m hmwin 0 (mem_ball_self S.spatial.bounds.Rtwo_pos)
  have hreal := F.second_origin t m
  rw [hreal] at hc
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_zero, add_zero] at hc
  exact hu.shift_slope_error hCA.le hσ (P.first_origin t m) hreal (hcurv m hmwin).1
    A (Real.sqrt (S.gamma t)) hA.le (Real.sqrt_nonneg _) hc

 theorem CharacteristicModel.window_weight_comparison {T : Type}
    [SemilatticeSup T] [Nonempty T] (M : CharacteristicModel T)
    (t : T) (m : ℕ) (u H E c : ℝ) (hσ : 0 < M.scales.sigma t)
    (hc : 0 ≤ c)
    (hw : ‖imaginarySpectral u (M.scales.sigma t)‖ < M.scales.spatial.bounds.Rminus)
    (htaylor : ‖M.family.phase t m (imaginarySpectral u (M.scales.sigma t)) -
      (M.scales.slope t m : ℂ) * imaginarySpectral u (M.scales.sigma t) -
      (M.scales.curvature t m : ℂ) * imaginarySpectral u (M.scales.sigma t) ^ 2 / 2‖ ≤ H)
    (hshift : |M.scales.slope t m / M.scales.sigma t - (stationaryShift M.scales M.family.phase t m).re| ≤ E)
    (hcurv : |M.scales.curvature t m / M.scales.sigma t ^ 2 - 1| ≤ c) :
    ‖M.weight t (imaginarySpectral u (M.scales.sigma t)) m -
        Complex.exp (I * (u : ℂ) * ((stationaryShift M.scales M.family.phase t m).re : ℂ) + ((u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      Real.exp (u ^ 2 / 2 + H + u ^ 2 / 2 * c) * (H + |u| * E + u ^ 2 / 2 * c) +
        (|u| / (M.scales.sigma t * M.scales.spatial.rate m)) * Real.exp (u ^ 2 / 2) := by
  let σ := M.scales.sigma t
  let a := M.scales.slope t m / σ
  let b := M.scales.curvature t m / σ ^ 2
  let V := (stationaryShift M.scales M.family.phase t m).re
  let z := -M.family.phase t m (imaginarySpectral u σ)
  let v := I * (u : ℂ) * (V : ℂ) + ((u ^ 2 / 2 : ℝ) : ℂ)
  have hH : 0 ≤ H := (norm_nonneg _).trans htaylor
  have hE : 0 ≤ E := (abs_nonneg _).trans hshift
  have hTaylor : ‖z - (I * (u : ℂ) * (a : ℂ) + ((u ^ 2 / 2 * b : ℝ) : ℂ))‖ ≤ H := by
    have he : z - (I * (u : ℂ) * (a : ℂ) + ((u ^ 2 / 2 * b : ℝ) : ℂ)) =
      -(M.family.phase t m (imaginarySpectral u σ) - (M.scales.slope t m : ℂ) * imaginarySpectral u σ -
        (M.scales.curvature t m : ℂ) * imaginarySpectral u σ ^ 2 / 2) := by
      dsimp [z, a, b, imaginarySpectral]
      push_cast
      have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      field_simp [hσC]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [he, norm_neg]
    exact htaylor
  have hexp := gaussian_exponent_comparison z u a b V H c hH hc hTaylor hcurv
  have hbound : ‖Complex.exp z - Complex.exp v‖ ≤
      Real.exp (u ^ 2 / 2 + H + u ^ 2 / 2 * c) * (H + |u| * E + u ^ 2 / 2 * c) :=
    hexp.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hshift (abs_nonneg u))) le_rfl)
      (Real.exp_pos _).le)
  let f := 1 - imaginarySpectral u σ / (M.scales.spatial.rate m : ℂ)
  have hn : ‖f⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_le_one₀ (by linarith [imaginary_terminal_norm u σ (M.scales.spatial.rate m) hσ (M.scales.spatial.rate_pos m)])).mpr
      (imaginary_terminal_norm u σ (M.scales.spatial.rate m) hσ (M.scales.spatial.rate_pos m))
  have he : M.weight t (imaginarySpectral u σ) m - Complex.exp v =
      f⁻¹ * (Complex.exp z - Complex.exp v) + (f⁻¹ - 1) * Complex.exp v := by
    rw [M.weight_phase t m _ hw]
    dsimp [f, z]
    ring
  have hnv : ‖Complex.exp v‖ = Real.exp (u ^ 2 / 2) := by
    rw [Complex.norm_exp]
    congr 1
    dsimp [v]
    rw [imaginary_linear_re, zero_add]
  change ‖M.weight t (imaginarySpectral u σ) m - Complex.exp v‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, hnv]
  exact add_le_add
    ((mul_le_mul hn hbound (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    (mul_le_mul_of_nonneg_right (imaginary_terminal_error u σ (M.scales.spatial.rate m) hσ
      (M.scales.spatial.rate_pos m)) (Real.exp_pos _).le)

end CollisionTail
