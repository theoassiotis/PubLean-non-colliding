module
public import Bernoulli.GaussianFrequencyTail
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Gaussian smoothing expressed as a physical density and as a Gaussian
average of characters. This uses the already normalized Gaussian law. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail

noncomputable def gaussianKernel {N : ℕ} (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ((Real.exp (-‖ε⁻¹ • (y - x)‖ ^ 2 / 2) : ℝ) : ℂ)

 theorem gaussianKernel_norm_le_one {N : ℕ} (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    ‖gaussianKernel ε x y‖ ≤ 1 := by
  unfold gaussianKernel
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ε⁻¹ • (y - x)‖])

 theorem gaussianSmooth_density {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (ε : ℝ) (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin N)) :
    gaussianSmooth f ε x =
      ((((2 * Real.pi) ^ (-(N : ℝ) / 2) * (ε ^ N)⁻¹ : ℝ)) : ℂ) *
        ∫ y, f y * gaussianKernel ε x y := by
  rw [gaussianSmooth, integral_standardGaussianMeasure]
  unfold gaussianExpectation
  let g (y : EuclideanSpace ℝ (Fin N)) := f y * gaussianKernel ε x y
  have he (z : EuclideanSpace ℝ (Fin N)) :
      g (x + ε • z) = f (x + ε • z) * ((Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) := by
    dsimp [g, gaussianKernel]
    have hs : ε⁻¹ • ((x + ε • z) - x) = z := by
      rw [add_sub_cancel_left, ← mul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    rw [hs]
  have hc := Measure.integral_comp_smul_of_nonneg volume (fun y => g (x + y)) ε (hR := hε.le)
  rw [integral_add_left_eq_self] at hc
  simp only [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul] at hc
  simp_rw [he] at hc
  rw [hc]
  push_cast
  ring

 theorem gaussianKernel_character {N : ℕ} (ε : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    gaussianKernel ε x y = ∫ z : EuclideanSpace ℝ (Fin N),
      Complex.exp (-(I * ((⟪y, ε⁻¹ • z⟫ : ℝ) : ℂ))) *
        Complex.exp (I * ((⟪x, ε⁻¹ • z⟫ : ℝ) : ℂ)) ∂standardGaussianMeasure N := by
  have hn : ‖ε⁻¹ • (y - x)‖ = ‖ε⁻¹ • (x - y)‖ := by rw [norm_smul, norm_smul, norm_sub_rev y x]
  have he : gaussianKernel ε x y = charFun (standardGaussianMeasure N) (ε⁻¹ • (x - y)) := by
    rw [standardGaussianMeasure_charFun]
    unfold gaussianKernel
    rw [hn, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [he, charFun_apply]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Complex.exp_add]
  congr 1
  simp only [inner_smul_right, inner_sub_right, real_inner_comm z, inner_smul_right]
  push_cast
  ring

noncomputable def gaussianKernelAverage {N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (ε : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℂ := ∫ x, gaussianKernel ε x y ∂μ

 theorem gaussianKernelAverage_character {N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μ] (ε : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    gaussianKernelAverage μ ε y = ∫ z : EuclideanSpace ℝ (Fin N),
      Complex.exp (-(I * ((⟪y, ε⁻¹ • z⟫ : ℝ) : ℂ))) * charFun μ (ε⁻¹ • z) ∂standardGaussianMeasure N := by
  let K (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
    Complex.exp (-(I * ((⟪y, ε⁻¹ • p.2⟫ : ℝ) : ℂ))) * Complex.exp (I * ((⟪p.1, ε⁻¹ • p.2⟫ : ℝ) : ℂ))
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hn (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) : ‖K p‖ = 1 := by
    dsimp [K]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    simp [Complex.mul_re]
  have hi : Integrable K (μ.prod (standardGaussianMeasure N)) :=
    (integrable_const (1 : ℝ)).mono' hK.aestronglyMeasurable (Eventually.of_forall fun p => (hn p).le)
  unfold gaussianKernelAverage
  simp_rw [gaussianKernel_character]
  rw [integral_integral_swap hi]
  congr 1
  funext z
  rw [integral_const_mul, charFun_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm I]

 theorem gaussianKernelAverage_norm {N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μ] (ε : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ‖gaussianKernelAverage μ ε y‖ ≤ 1 := by
  have hc : Continuous (fun x => gaussianKernel ε x y) := by unfold gaussianKernel; fun_prop
  have hi : Integrable (fun x => gaussianKernel ε x y) μ :=
    (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => gaussianKernel_norm_le_one ε x y)
  apply (norm_integral_le_integral_norm _).trans
  have hh := integral_mono hi.norm (integrable_const (1 : ℝ)) (fun x => gaussianKernel_norm_le_one ε x y)
  simpa only [integral_const, probReal_univ, one_smul] using hh

 theorem gaussianKernelAverage_comparison {N : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    ‖gaussianKernelAverage μ ε y - gaussianKernelAverage ν ε y‖ ≤
      ∫ z : EuclideanSpace ℝ (Fin N), ‖charFun μ (ε⁻¹ • z) - charFun ν (ε⁻¹ • z)‖ ∂standardGaussianMeasure N := by
  have hi (P : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure P] :
      Integrable (fun z => Complex.exp (-(I * ((⟪y, ε⁻¹ • z⟫ : ℝ) : ℂ))) * charFun P (ε⁻¹ • z)) (standardGaussianMeasure N) := by
    have hm : AEStronglyMeasurable (fun z => Complex.exp (-(I * ((⟪y, ε⁻¹ • z⟫ : ℝ) : ℂ))) * charFun P (ε⁻¹ • z)) (standardGaussianMeasure N) := by
      have hchar := (stronglyMeasurable_charFun (μ := P)).measurable.comp (show Measurable (fun z : EuclideanSpace ℝ (Fin N) => ε⁻¹ • z) by fun_prop)
      exact ((show Continuous (fun z : EuclideanSpace ℝ (Fin N) => Complex.exp (-(I * ((⟪y, ε⁻¹ • z⟫ : ℝ) : ℂ)))) by fun_prop).measurable.mul hchar).aestronglyMeasurable
    apply (integrable_const (1 : ℝ)).mono' hm
    filter_upwards with z
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, neg_zero, Real.exp_zero, one_mul]
    exact norm_charFun_le_one _
  rw [gaussianKernelAverage_character, gaussianKernelAverage_character, ← integral_sub (hi μ) (hi ν)]
  apply (norm_integral_le_integral_norm _).trans_eq
  congr 1
  funext z
  rw [← mul_sub, norm_mul, Complex.norm_exp]
  simp [Complex.mul_re]

end CollisionTail
