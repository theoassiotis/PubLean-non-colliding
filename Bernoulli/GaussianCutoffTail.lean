module
public import Bernoulli.GaussianJointCharacteristic

/-! Real-power tail estimates used to remove the physical-space cutoff in
Proposition 3.5. These apply to both endpoint and Gaussian measures. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem polynomial_tail_pointwise (x A p q : ℝ) (hA : 1 ≤ A) (hx : A < x)
    (hq : 0 ≤ q) (hpq : q ≤ p) :
    1 + x ^ q ≤ 2 * A ^ (q - p) * x ^ p := by
  have hAp : 0 < A := by linarith
  have hxp : 0 < x := hAp.trans hx
  have h₁ : 1 ≤ x ^ q := Real.one_le_rpow (by linarith) hq
  have h₂ : x ^ (q - p) ≤ A ^ (q - p) :=
    Real.rpow_le_rpow_of_nonpos hAp hx.le (by linarith)
  have he : x ^ p * x ^ (q - p) = x ^ q := by
    rw [← Real.rpow_add hxp]
    congr 1
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hxp.le p)
  rw [he] at h₃
  nlinarith

 theorem GaussianTest.tail_integrable_bound {N : ℕ} {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH : GaussianTest H) (μ : Measure (EuclideanSpace ℝ (Fin N))) (A p : ℝ)
    (hA : 1 ≤ A) (hp : hH.q ≤ p) (hi : Integrable (fun v => ‖v‖ ^ p) μ) :
    Integrable ({v | A < ‖v‖}.indicator (fun v => ‖H v‖)) μ ∧
    (∫ v, {v | A < ‖v‖}.indicator (fun v => ‖H v‖) v ∂μ) ≤
      (2 * hH.C * A ^ (hH.q - p)) * (∫ v, ‖v‖ ^ p ∂μ) := by
  let S := {v : EuclideanSpace ℝ (Fin N) | A < ‖v‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have hAp : 0 < A := by linarith
  have hconst : 0 ≤ 2 * hH.C * A ^ (hH.q - p) := by have := hH.C_pos; positivity
  have hb (v : EuclideanSpace ℝ (Fin N)) : S.indicator (fun v => ‖H v‖) v ≤
      (2 * hH.C * A ^ (hH.q - p)) * ‖v‖ ^ p := by
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv]
      apply (hH.growth v).trans
      have hh := mul_le_mul_of_nonneg_left (polynomial_tail_pointwise ‖v‖ A p hH.q hA hv hH.q_nonneg hp) hH.C_pos.le
      convert hh using 1; ring
    · rw [Set.indicator_of_notMem hv]
      exact mul_nonneg hconst (Real.rpow_nonneg (norm_nonneg _) _)
  have hiB := hi.const_mul (2 * hH.C * A ^ (hH.q - p))
  have hiT : Integrable (S.indicator (fun v => ‖H v‖)) μ := by
    apply hiB.mono' ((hH.continuous.norm.measurable.indicator hS).aestronglyMeasurable)
    exact Eventually.of_forall fun v => by
      have hn : 0 ≤ S.indicator (fun v => ‖H v‖) v := Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb v
  refine ⟨hiT, (integral_mono hiT hiB hb).trans_eq ?_⟩
  exact integral_const_mul _ _

 theorem GaussianTest.cutoff_error_bound {N : ℕ} {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH : GaussianTest H) (μ : Measure (EuclideanSpace ℝ (Fin N))) (χ : EuclideanSpace ℝ (Fin N) → ℝ)
    (hχ : Measurable χ) (A p : ℝ) (hA : 1 ≤ A) (hp : hH.q ≤ p)
    (hχ₀ : ∀ v, 0 ≤ χ v) (hχ₁ : ∀ v, χ v ≤ 1)
    (hχball : ∀ v, ‖v‖ ≤ A → χ v = 1)
    (hi : Integrable (fun v => ‖v‖ ^ p) μ) :
    Integrable (fun v => H v - H v * (χ v : ℂ)) μ ∧
    ‖∫ v, (H v - H v * (χ v : ℂ)) ∂μ‖ ≤
      (2 * hH.C * A ^ (hH.q - p)) * (∫ v, ‖v‖ ^ p ∂μ) := by
  obtain ⟨hiT, hInt⟩ := hH.tail_integrable_bound μ A p hA hp hi
  let S := {v : EuclideanSpace ℝ (Fin N) | A < ‖v‖}
  have hb (v : EuclideanSpace ℝ (Fin N)) : ‖H v - H v * (χ v : ℂ)‖ ≤ S.indicator (fun v => ‖H v‖) v := by
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv]
      have he : H v - H v * (χ v : ℂ) = H v * ((1 - χ v : ℝ) : ℂ) := by push_cast; ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχ₁ v))]
      have hh := mul_le_mul_of_nonneg_left (show 1 - χ v ≤ 1 by linarith [hχ₀ v]) (norm_nonneg (H v))
      simpa only [mul_one] using hh
    · have hv₁ : ‖v‖ ≤ A := le_of_not_gt hv
      rw [hχball v hv₁, Complex.ofReal_one, mul_one, sub_self, norm_zero, Set.indicator_of_notMem hv]
  have hiErr : Integrable (fun v => H v - H v * (χ v : ℂ)) μ := by
    apply hiT.mono' ((hH.continuous.measurable.sub (hH.continuous.measurable.mul hχ.complex_ofReal)).aestronglyMeasurable)
    exact Eventually.of_forall hb
  refine ⟨hiErr, (norm_integral_le_integral_norm _).trans ?_⟩
  exact (integral_mono hiErr.norm hiT hb).trans hInt

end CollisionTail
