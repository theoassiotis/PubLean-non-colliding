module
public import Bernoulli.GaussianLimitStatement

/-! The polynomially growing observables in Proposition 3.5 are integrable
on the endpoint window, as a consequence of the proved Proposition 3.4. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem rpow_le_one_add_higher (x q : ℝ) (hx : 0 ≤ x) (hq : 0 ≤ q) :
    x ^ q ≤ 1 + x ^ (q + 2) := by
  by_cases h : x ≤ 1
  · exact (Real.rpow_le_one hx h hq).trans (by linarith [Real.rpow_nonneg hx (q + 2)])
  · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (show q ≤ q + 2 by linarith)
    linarith

 theorem GaussianTest.window_integrable {T : Type} [Preorder T] {N : ℕ}
    {H : EuclideanSpace ℝ (Fin N) → ℂ} (hH : GaussianTest H)
    (S : ScaleData T) (phase : T → ℕ → ℂ → ℂ) (t : T)
    (μ : Measure (Fin N → ℕ)) [IsProbabilityMeasure μ]
    (hi : Integrable (windowMoment S phase (hH.q + 2) t) μ) :
    Integrable (windowObservable S phase H t) μ := by
  have hbound (y : Fin N → ℕ) : ‖windowObservable S phase H t y‖ ≤
      hH.C * (2 + windowMoment S phase (hH.q + 2) t y) := by
    unfold windowObservable windowMoment
    split_ifs with hwin
    · have hg := hH.growth (stationaryVector S phase t y)
      have hp := rpow_le_one_add_higher ‖stationaryVector S phase t y‖ hH.q (norm_nonneg _) hH.q_nonneg
      nlinarith [mul_le_mul_of_nonneg_left hp hH.C_pos.le]
    · simp only [norm_zero]
      have := hH.C_pos
      positivity
  have hiB : Integrable (fun y => hH.C * (2 + windowMoment S phase (hH.q + 2) t y)) μ := by
    convert! ((integrable_const (2 : ℝ)).add hi).const_mul hH.C using 1
  exact hiB.mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall hbound)

 theorem Spatial.gaussianTest_integrable_eventually (E : Spatial) (C : Cesaro E.rate)
    (N : ℕ) (x : Fin N → ℕ) (H : EuclideanSpace ℝ (Fin N) → ℂ) (hH : GaussianTest H) :
    ∀ᶠ t : ℝ≥0 in atTop, Integrable (windowObservable (E.scales C) E.phase H t)
      (Measure.pi (fun i => PureBirth.law E.toPureBirth t (x i))) := by
  obtain ⟨T₀, ht⟩ := E.proposition_3_4_184_paper C N (hH.q + 2) (by linarith [hH.q_nonneg])
  obtain ⟨_, _, ht⟩ := ht x
  filter_upwards [eventually_ge_atTop T₀] with t ht₀
  exact hH.window_integrable (E.scales C) E.phase t _ (ht t ht₀).1

 theorem Discrete.gaussianTest_integrable_eventually (E : Discrete) (C : Cesaro E.rate)
    (N : ℕ) (x : Fin N → ℕ) (H : EuclideanSpace ℝ (Fin N) → ℂ) (hH : GaussianTest H) :
    ∀ᶠ t : ℕ in atTop, Integrable (windowObservable (E.scales C) E.phase H t)
      (Measure.pi (fun i => (Mixed.endpointLaw E.toMixed 0 t (x i)).toMeasure)) := by
  obtain ⟨T₀, ht⟩ := E.proposition_3_4_184_paper C N (hH.q + 2) (by linarith [hH.q_nonneg])
  obtain ⟨_, _, ht⟩ := ht x
  filter_upwards [eventually_ge_atTop T₀] with t ht₀
  exact hH.window_integrable (E.scales C) E.phase t _ (ht t ht₀).1

end CollisionTail
