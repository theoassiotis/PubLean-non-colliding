module
public import Bernoulli.GaussianCutoffScales

/-! Quantitative smoothing for the actual polynomially growing test cutoff. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail

 theorem GaussianTest.cutoff_smoothing_bound {N : ℕ} {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH : GaussianTest H) (A ε R δ : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) (hR : 0 < R) (hδ : 0 ≤ δ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcf : ∀ u : EuclideanSpace ℝ (Fin N), ‖u‖ ≤ R → ‖charFun μ u - charFun ν u‖ ≤ δ) :
    let B := hH.C * (1 + (2 * A) ^ hH.q)
    ‖(∫ v, cutoffObservable H A v ∂μ) - ∫ v, cutoffObservable H A v ∂ν‖ ≤
      4 * B * ε * (∫ z : EuclideanSpace ℝ (Fin N), ‖z‖ ∂standardGaussianMeasure N) +
        B * Real.exp (2 * A ^ 2) * (ε ^ N)⁻¹ *
          (δ + 2 * Real.exp (-(ε * R) ^ 2 / 4) *
            (∫ z : EuclideanSpace ℝ (Fin N), Real.exp (‖z‖ ^ 2 / 4) ∂standardGaussianMeasure N)) := by
  dsimp only
  let B := hH.C * (1 + (2 * A) ^ hH.q)
  let f := cutoffObservable H A
  have hB : 0 ≤ B := by dsimp [B]; have := hH.C_pos; positivity
  have hc : Continuous f := hH.continuous.mul (Complex.continuous_ofReal.comp (physicalCutoff_continuous A))
  have hb (v : EuclideanSpace ℝ (Fin N)) : ‖f v‖ ≤ B := hH.cutoff_norm_bound A hA v
  have hLip (v w : EuclideanSpace ℝ (Fin N)) : ‖f v - f w‖ ≤ (2 * B) * ‖v - w‖ := by
    simpa only [B, mul_assoc] using hH.cutoff_lipschitz A hA v w
  have hs (v : EuclideanSpace ℝ (Fin N)) (hv : 2 * A ≤ ‖v‖) : f v = 0 := by
    dsimp [f, cutoffObservable]
    rw [physicalCutoff_zero A (by linarith) v hv, Complex.ofReal_zero, mul_zero]
  obtain ⟨hF, hL1⟩ := compact_gaussian_L1_bound f hc A B (by linarith) hB hb hs
  have hμ := gaussianSmooth_expectation_error f hc B (2 * B) ε (by positivity) hε.le hb hLip μ
  have hν := gaussianSmooth_expectation_error f hc B (2 * B) ε (by positivity) hε.le hb hLip ν
  have hmid := gaussianSmooth_expectation_comparison f hF ε hε μ ν
  have ht := gaussian_frequency_exponential_bound μ ν ε R δ hε hR hδ hcf
  have hExp : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin N), Real.exp (‖z‖ ^ 2 / 4) ∂standardGaussianMeasure N :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have hcoef : ((2 * Real.pi) ^ (-(N : ℝ) / 2) * (ε ^ N)⁻¹) * (∫ y, ‖f y‖) ≤
      B * Real.exp (2 * A ^ 2) * (ε ^ N)⁻¹ := by
    have hh := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ (2 * Real.pi) ^ (-(N : ℝ) / 2) * (ε ^ N)⁻¹ by positivity)
    apply hh.trans_eq
    have hp : 0 < (2 * Real.pi) ^ (-(N : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    field_simp
  have hcentral := hmid.trans (mul_le_mul hcoef ht
    (integral_nonneg fun _ => norm_nonneg _) (by positivity))
  have he : (∫ v, f v ∂μ) - ∫ v, f v ∂ν =
      -((∫ v, gaussianSmooth f ε v ∂μ) - ∫ v, f v ∂μ) +
      ((∫ v, gaussianSmooth f ε v ∂μ) - ∫ v, gaussianSmooth f ε v ∂ν) +
      ((∫ v, gaussianSmooth f ε v ∂ν) - ∫ v, f v ∂ν) := by ring
  rw [he]
  let a := -((∫ v, gaussianSmooth f ε v ∂μ) - ∫ v, f v ∂μ)
  let b := (∫ v, gaussianSmooth f ε v ∂μ) - ∫ v, gaussianSmooth f ε v ∂ν
  let c := (∫ v, gaussianSmooth f ε v ∂ν) - ∫ v, f v ∂ν
  have hh : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  dsimp only [a, b, c] at hh
  rw [norm_neg] at hh
  have hsum := add_le_add (add_le_add hμ hcentral) hν
  exact hh.trans (hsum.trans_eq (by ring))

end CollisionTail
