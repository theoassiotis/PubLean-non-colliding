module
public import Bernoulli.InverseRateMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities

/-! Transfer of inverse-rate moments to the selected stationary coordinates. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem StationaryProperties.shift_le_slope {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ} (P : StationaryProperties S phase)
    (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
      ‖stationaryShift S phase t m‖ ≤ 4 * |S.slope t m| / S.sigma t := by
  obtain ⟨_, _, _, _, _, ht⟩ := P
  filter_upwards [ht, S.curvature_positive_eventually hm, S.sigma_pos_eventually hm]
    with t ht hcurv hσ m hmwin
  obtain ⟨u, hu⟩ := ht m hmwin
  obtain ⟨hlo, _, hc⟩ := hcurv m hmwin
  rw [hu.normalized, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ,
    Complex.norm_real, Real.norm_eq_abs]
  have hn := hu.newton_size
  rw [abs_div, abs_of_pos hc] at hn
  have hn₁ : |u| * S.curvature t m ≤ 2 * |S.slope t m| := by
    have := (le_div_iff₀ hc).mp (show |u| ≤ (2 * |S.slope t m|) / S.curvature t m by simpa only [mul_div_assoc] using hn)
    exact this
  have hh := mul_le_mul_of_nonneg_right hlo (abs_nonneg u)
  apply (le_div_iff₀ hσ).mpr
  nlinarith

 theorem stationary_normalized_domination {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : InverseRateMomentModel T) (S : ScaleData T) (phase : T → ℕ → ℂ → ℂ)
    (P : StationaryProperties S phase) (hm : Tendsto S.mean atTop atTop)
    (hslope : ∀ t m, S.slope t m = M.slope t m)
    (hlinear : ∃ d : ℝ, 0 < d ∧ ∀ᶠ t in atTop, d * (1 + M.clock t) ≤ S.sigma t ^ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop, ∀ m, S.inWindow t m →
      ‖stationaryShift S phase t m‖ ≤ K * M.normalizedSlope t m := by
  obtain ⟨d, hd, ht⟩ := hlinear
  have hsd := Real.sqrt_pos.mpr hd
  have hδ := M.spatial.bounds.momentRadius_pos
  refine ⟨8 / (M.spatial.bounds.momentRadius * Real.sqrt d), by positivity, ?_⟩
  filter_upwards [P.shift_le_slope hm, S.sigma_pos_eventually hm, ht] with t hbound hσ ht m hmwin
  have hT : 0 < 1 + M.clock t := by linarith [M.clock_nonneg t]
  have hsT := Real.sqrt_pos.mpr hT
  have hσlo : Real.sqrt d * Real.sqrt (1 + M.clock t) ≤ S.sigma t := by
    have hh := Real.sqrt_le_sqrt ht
    rwa [Real.sqrt_mul hd.le, Real.sqrt_sq_eq_abs, abs_of_pos hσ] at hh
  calc
    _ ≤ 4 * |M.slope t m| / S.sigma t := by simpa only [hslope] using hbound m hmwin
    _ ≤ 4 * |M.slope t m| / (Real.sqrt d * Real.sqrt (1 + M.clock t)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hsd hsT) hσlo
    _ = (8 / (M.spatial.bounds.momentRadius * Real.sqrt d)) * M.normalizedSlope t m := by
      unfold InverseRateMomentModel.normalizedSlope
      field_simp
      ring

noncomputable def stationaryVector {T : Type} {N : ℕ} (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) (t : T) (y : Fin N → ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => (stationaryShift S phase t (y i)).re)

/-- Coordinatewise identification with the normalization in Definition 1.18. -/
theorem stationaryVector_apply {T : Type} {N : ℕ} (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) (t : T) (y : Fin N → ℕ) (i : Fin N) :
    (stationaryVector S phase t y) i =
      -S.sigma t * (Stationary.selectedZero (iteratedDeriv 1 (phase t (y i)))).re := by
  change (stationaryShift S phase t (y i)).re = _
  simp [stationaryShift, Stationary.normalized, Complex.mul_re]

/-- On the endpoint window the real vector agrees with the complex selection. -/
theorem StationaryProperties.vector_real_eventually {T : Type} [Preorder T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ} (P : StationaryProperties S phase) :
    ∀ᶠ t in atTop, ∀ (N : ℕ) (y : Fin N → ℕ), (∀ i, S.inWindow t (y i)) → ∀ i,
      ((stationaryVector S phase t y) i : ℂ) = stationaryShift S phase t (y i) := by
  filter_upwards [P.shift_real_eventually] with t ht N y hy i
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using (ht (y i) (hy i)).symm

 theorem euclidean_rpow_le_sum {N : ℕ} (v : EuclideanSpace ℝ (Fin N))
    (p : ℝ) (hp : 2 ≤ p) :
    ‖v‖ ^ p ≤ (N : ℝ) ^ (p / 2 - 1) * ∑ i, |v i| ^ p := by
  have he : ‖v‖ ^ p = (∑ i, (v i) ^ 2) ^ (p / 2) := by
    rw [← EuclideanSpace.real_norm_sq_eq, ← Real.rpow_natCast_mul (norm_nonneg v)]
    congr 1
    push_cast
    ring
  rw [he]
  have hh := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun i : Fin N => (v i) ^ 2) (show 1 ≤ p / 2 by linarith) (fun _ _ => sq_nonneg _)
  simp only [Finset.card_univ, Fintype.card_fin] at hh
  convert hh using 2
  apply Finset.sum_congr rfl
  intro i _
  rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg (v i))]
  congr 1
  push_cast
  ring

end CollisionTail
