module
public import Bernoulli.GaussianCutoffConvergence

/-! Integrability and cutoff removal under the endpoint-restricted law. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail

 theorem GaussianTest.integrable_of_moment {N : ℕ} {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH : GaussianTest H) (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μ]
    (p : ℝ) (hp : hH.q ≤ p) (hi : Integrable (fun v => ‖v‖ ^ p) μ) : Integrable H μ := by
  have hb (v : EuclideanSpace ℝ (Fin N)) : ‖H v‖ ≤ 2 * hH.C * (1 + ‖v‖ ^ p) := by
    have hx : ‖v‖ ^ hH.q ≤ 1 + ‖v‖ ^ p := by
      by_cases hv : ‖v‖ ≤ 1
      · have hh := Real.rpow_le_one (norm_nonneg v) hv hH.q_nonneg
        linarith [Real.rpow_nonneg (norm_nonneg v) p]
      · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hv) hp
        linarith
    have hh := mul_le_mul_of_nonneg_left hx hH.C_pos.le
    have h0 := Real.rpow_nonneg (norm_nonneg v) p
    have hC := hH.C_pos
    nlinarith [hH.growth v, mul_nonneg hC.le h0]
  have hiB : Integrable (fun v => 2 * hH.C * (1 + ‖v‖ ^ p)) μ := by
    convert! ((integrable_const (1 : ℝ)).add hi).const_mul (2 * hH.C) using 1
  exact hiB.mono' hH.continuous.aestronglyMeasurable (Eventually.of_forall hb)

 theorem GaussianTest.cutoff_integral_error {N : ℕ} {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH : GaussianTest H) (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure μ]
    (A p : ℝ) (hA : 1 ≤ A) (hp : hH.q ≤ p) (hi : Integrable (fun v => ‖v‖ ^ p) μ) :
    ‖(∫ v, H v ∂μ) - ∫ v, cutoffObservable H A v ∂μ‖ ≤
      (2 * hH.C * A ^ (hH.q - p)) * (∫ v, ‖v‖ ^ p ∂μ) := by
  have hiH := hH.integrable_of_moment μ p hp hi
  have hc : Continuous (cutoffObservable H A) := hH.continuous.mul (Complex.continuous_ofReal.comp (physicalCutoff_continuous A))
  have hiC : Integrable (cutoffObservable H A) μ :=
    (integrable_const (hH.C * (1 + (2 * A) ^ hH.q))).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun v => hH.cutoff_norm_bound A hA v)
  have hh := (hH.cutoff_error_bound μ (physicalCutoff A) (physicalCutoff_continuous A).measurable A p hA hp
    (physicalCutoff_nonneg A) (physicalCutoff_le_one A) (physicalCutoff_one A (by linarith)) hi).2
  change ‖∫ v, (H v - cutoffObservable H A v) ∂μ‖ ≤ _ at hh
  rwa [integral_sub hiH hiC] at hh

 theorem GaussianModel.windowVectorLaw_integrable_iff {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : GaussianModel T) {N : ℕ} (t : T) (x : Fin N → ℕ)
    (H : EuclideanSpace ℝ (Fin N) → ℂ) (hH : Measurable H) :
    Integrable H (M.windowVectorLaw t x) ↔
      Integrable (windowObservable M.scales M.family.phase H t) (M.productLaw t x) := by
  have he : (M.productWindow (N := N) t).indicator (fun y : Fin N → ℕ => H (stationaryVector M.scales M.family.phase t y)) =
      windowObservable M.scales M.family.phase H t := by
    classical
    funext y
    simp [windowObservable, GaussianModel.productWindow, Set.indicator]
  rw [GaussianModel.windowVectorLaw, integrable_map_measure hH.aestronglyMeasurable (measurable_of_countable _).aemeasurable]
  change IntegrableOn (fun y => H (stationaryVector M.scales M.family.phase t y)) (M.productWindow t) (M.productLaw t x) ↔ _
  rw [← integrable_indicator_iff (M.productWindow_measurable t), he]

 theorem norm_chain_four (a b c d e : ℂ) :
    ‖a - e‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ + ‖d - e‖ := by
  have he : a - e = (a - b) + (b - c) + (c - d) + (d - e) := by ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

end CollisionTail
