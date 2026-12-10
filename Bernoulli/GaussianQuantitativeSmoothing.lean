module
public import Bernoulli.GaussianSmoothingKernel

/-! Quantitative smoothing from the actual characteristic functions, using
the Gaussian character kernel. Every Fubini interchange has an L1 majorant. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail

 theorem gaussianSmooth_expectation_kernel {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (hF : Integrable f) (ε : ℝ) (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μ] :
    (∫ x, gaussianSmooth f ε x ∂μ) =
      ((((2 * Real.pi) ^ (-(N : ℝ) / 2) * (ε ^ N)⁻¹ : ℝ)) : ℂ) *
        ∫ y, f y * gaussianKernelAverage μ ε y := by
  have hK : Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) => gaussianKernel ε p.1 p.2) := by
    unfold gaussianKernel
    fun_prop
  have hmaj : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) => (1 : ℝ) * ‖f p.2‖) (μ.prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod hF.norm
  have hi : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) => f p.2 * gaussianKernel ε p.1 p.2) (μ.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) => f p.2 * gaussianKernel ε p.1 p.2) (μ.prod volume) := by
      convert! hF.aestronglyMeasurable.comp_snd.mul hK.aestronglyMeasurable using 1
    apply hmaj.mono' hm
    filter_upwards with p
    rw [norm_mul, one_mul]
    exact (mul_le_mul_of_nonneg_left (gaussianKernel_norm_le_one ε p.1 p.2) (norm_nonneg _)).trans_eq (mul_one _)
  simp_rw [gaussianSmooth_density f ε hε]
  rw [integral_const_mul, integral_integral_swap hi]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change (∫ x, f y * gaussianKernel ε x y ∂μ) = f y * gaussianKernelAverage μ ε y
    rw [integral_const_mul]
    rfl

 theorem gaussianSmooth_expectation_comparison {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (hF : Integrable f) (ε : ℝ) (hε : 0 < ε)
    (μ ν : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ‖(∫ x, gaussianSmooth f ε x ∂μ) - ∫ x, gaussianSmooth f ε x ∂ν‖ ≤
      ((2 * Real.pi) ^ (-(N : ℝ) / 2) * (ε ^ N)⁻¹) * (∫ y, ‖f y‖) *
        (∫ z : EuclideanSpace ℝ (Fin N), ‖charFun μ (ε⁻¹ • z) - charFun ν (ε⁻¹ • z)‖ ∂standardGaussianMeasure N) := by
  let D := ∫ z : EuclideanSpace ℝ (Fin N), ‖charFun μ (ε⁻¹ • z) - charFun ν (ε⁻¹ • z)‖ ∂standardGaussianMeasure N
  have hD : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
  have hi (P : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure P] :
      Integrable (fun y => f y * gaussianKernelAverage P ε y) := by
    have hK : Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) => gaussianKernel ε p.1 p.2) := by
      unfold gaussianKernel
      fun_prop
    have hAvg : StronglyMeasurable (gaussianKernelAverage P ε) := hK.stronglyMeasurable.integral_prod_left'
    have hm : AEStronglyMeasurable (fun y => f y * gaussianKernelAverage P ε y) volume := by
      convert! hF.aestronglyMeasurable.mul hAvg.aestronglyMeasurable using 1
    apply hF.norm.mono' hm
    exact Eventually.of_forall fun y => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (gaussianKernelAverage_norm P ε y) (norm_nonneg _)).trans_eq (mul_one _)
  have hiDiff : Integrable (fun y => f y * (gaussianKernelAverage μ ε y - gaussianKernelAverage ν ε y)) := by
    have hh := (hi μ).sub (hi ν)
    convert! hh using 1
    funext y
    simp only [Pi.sub_apply]
    ring
  have hbound : ‖(∫ y, f y * gaussianKernelAverage μ ε y) - ∫ y, f y * gaussianKernelAverage ν ε y‖ ≤
      (∫ y, ‖f y‖) * D := by
    rw [← integral_sub (hi μ) (hi ν)]
    simp_rw [← mul_sub]
    apply (norm_integral_le_integral_norm _).trans
    have hh := integral_mono hiDiff.norm (hF.norm.mul_const D) (fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (gaussianKernelAverage_comparison μ ν ε y) (norm_nonneg _))
    rwa [integral_mul_const] at hh
  rw [gaussianSmooth_expectation_kernel f hF ε hε μ, gaussianSmooth_expectation_kernel f hF ε hε ν,
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (2 * Real.pi) ^ (-(N : ℝ) / 2) * (ε ^ N)⁻¹ by positivity)]
  have hh := mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ (2 * Real.pi) ^ (-(N : ℝ) / 2) * (ε ^ N)⁻¹ by positivity)
  simpa only [mul_assoc] using hh

/-- A complete compact-test smoothing inequality. All dimensions, including
zero, and arbitrary real positive smoothing/frequency scales are covered. -/
 theorem quantitative_gaussian_smoothing {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (hf : Continuous f) (hF : Integrable f) (B L ε R δ : ℝ)
    (hL : 0 ≤ L) (hε : 0 < ε) (hR : 0 < R) (hδ : 0 ≤ δ)
    (hb : ∀ x, ‖f x‖ ≤ B) (hLip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖)
    (μ ν : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcf : ∀ u : EuclideanSpace ℝ (Fin N), ‖u‖ ≤ R → ‖charFun μ u - charFun ν u‖ ≤ δ)
    (k : ℕ) :
    ‖(∫ x, f x ∂μ) - ∫ x, f x ∂ν‖ ≤
      2 * L * ε * (∫ z : EuclideanSpace ℝ (Fin N), ‖z‖ ∂standardGaussianMeasure N) +
        ((2 * Real.pi) ^ (-(N : ℝ) / 2) * (ε ^ N)⁻¹) * (∫ y, ‖f y‖) *
          (δ + (2 / (ε * R) ^ k) * (∫ z : EuclideanSpace ℝ (Fin N), ‖z‖ ^ k ∂standardGaussianMeasure N)) := by
  have hμ := gaussianSmooth_expectation_error f hf B L ε hL hε.le hb hLip μ
  have hν := gaussianSmooth_expectation_error f hf B L ε hL hε.le hb hLip ν
  have hmid := gaussianSmooth_expectation_comparison f hF ε hε μ ν
  have htail := gaussian_frequency_tail_bound μ ν ε R δ hε hR hδ k hcf
  have hcoef : 0 ≤ ((2 * Real.pi) ^ (-(N : ℝ) / 2) * (ε ^ N)⁻¹) * (∫ y, ‖f y‖) := by
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hmiddle := hmid.trans (mul_le_mul_of_nonneg_left htail hcoef)
  have he : (∫ x, f x ∂μ) - ∫ x, f x ∂ν =
      -((∫ x, gaussianSmooth f ε x ∂μ) - ∫ x, f x ∂μ) +
      ((∫ x, gaussianSmooth f ε x ∂μ) - ∫ x, gaussianSmooth f ε x ∂ν) +
      ((∫ x, gaussianSmooth f ε x ∂ν) - ∫ x, f x ∂ν) := by ring
  rw [he]
  let a := -((∫ x, gaussianSmooth f ε x ∂μ) - ∫ x, f x ∂μ)
  let b := (∫ x, gaussianSmooth f ε x ∂μ) - ∫ x, gaussianSmooth f ε x ∂ν
  let c := (∫ x, gaussianSmooth f ε x ∂ν) - ∫ x, f x ∂ν
  have hh : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  dsimp only [a, b, c] at hh
  rw [norm_neg] at hh
  have hb₁ := add_le_add (add_le_add hμ hmiddle) hν
  exact hh.trans (hb₁.trans_eq (by ring))

end CollisionTail
