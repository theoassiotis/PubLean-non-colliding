module
public import Bernoulli.GaussianPhysicalCutoff

/-! Quantitative Gaussian smoothing in physical space. The first Gaussian
moment gives the explicit Lipschitz smoothing error. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

noncomputable def gaussianSmooth {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∫ z, f (x + ε • z) ∂standardGaussianMeasure N

 theorem gaussianSmooth_integrand_integrable {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (hf : Continuous f) (B ε : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) (x : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun z => f (x + ε • z)) (standardGaussianMeasure N) := by
  exact (integrable_const B).mono' (by fun_prop) (Eventually.of_forall fun z => hb _)

 theorem gaussianSmooth_norm_bound {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (hf : Continuous f) (B ε : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) (x : EuclideanSpace ℝ (Fin N)) :
    ‖gaussianSmooth f ε x‖ ≤ B := by
  have hi := gaussianSmooth_integrand_integrable f hf B ε hb x
  apply (norm_integral_le_integral_norm _).trans
  have hh := integral_mono hi.norm (integrable_const B) (fun z => hb (x + ε • z))
  simpa only [integral_const, probReal_univ, one_smul] using hh

 theorem gaussianSmooth_lipschitz {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (hf : Continuous f) (B L ε : ℝ) (hb : ∀ x, ‖f x‖ ≤ B)
    (hLip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) (x y : EuclideanSpace ℝ (Fin N)) :
    ‖gaussianSmooth f ε x - gaussianSmooth f ε y‖ ≤ L * ‖x - y‖ := by
  have hix := gaussianSmooth_integrand_integrable f hf B ε hb x
  have hiy := gaussianSmooth_integrand_integrable f hf B ε hb y
  unfold gaussianSmooth
  rw [← integral_sub hix hiy]
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (fun z => f (x + ε • z) - f (y + ε • z)) (standardGaussianMeasure N) := by
    convert! hix.sub hiy using 1
  have hb₁ (z : EuclideanSpace ℝ (Fin N)) : ‖f (x + ε • z) - f (y + ε • z)‖ ≤ L * ‖x - y‖ := by
    have he : (x + ε • z) - (y + ε • z) = x - y := by abel
    simpa only [he] using hLip (x + ε • z) (y + ε • z)
  have hh := integral_mono hi.norm (integrable_const (L * ‖x - y‖)) hb₁
  simpa only [integral_const, probReal_univ, one_smul] using hh

 theorem gaussianSmooth_continuous {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (hf : Continuous f) (B L ε : ℝ) (hL : 0 ≤ L) (hb : ∀ x, ‖f x‖ ≤ B)
    (hLip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) : Continuous (gaussianSmooth f ε) := by
  have hh : LipschitzWith ⟨L, hL⟩ (gaussianSmooth f ε) := LipschitzWith.of_dist_le_mul (fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖gaussianSmooth f ε x - gaussianSmooth f ε y‖ ≤ L * ‖x - y‖
    exact gaussianSmooth_lipschitz f hf B L ε hb hLip x y)
  exact hh.continuous

 theorem gaussianSmooth_pointwise_error {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (hf : Continuous f) (B L ε : ℝ) (_hL : 0 ≤ L) (hε : 0 ≤ ε) (hb : ∀ x, ‖f x‖ ≤ B)
    (hLip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) (x : EuclideanSpace ℝ (Fin N)) :
    ‖gaussianSmooth f ε x - f x‖ ≤
      L * ε * (∫ z : EuclideanSpace ℝ (Fin N), ‖z‖ ∂standardGaussianMeasure N) := by
  have hix := gaussianSmooth_integrand_integrable f hf B ε hb x
  have hiN : Integrable (fun z : EuclideanSpace ℝ (Fin N) => ‖z‖) (standardGaussianMeasure N) := by
    simpa only [Real.rpow_one] using standardGaussian_norm_moment N 1 (by norm_num)
  have hiD : Integrable (fun z => f (x + ε • z) - f x) (standardGaussianMeasure N) := by
    convert! hix.sub (integrable_const (f x)) using 1
  have he : gaussianSmooth f ε x - f x = ∫ z, f (x + ε • z) - f x ∂standardGaussianMeasure N := by
    rw [integral_sub hix (integrable_const (f x))]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  rw [he]
  apply (norm_integral_le_integral_norm _).trans
  have hb₁ (z : EuclideanSpace ℝ (Fin N)) : ‖f (x + ε • z) - f x‖ ≤ (L * ε) * ‖z‖ := by
    have hh := hLip (x + ε • z) x
    have he₁ : (x + ε • z) - x = ε • z := by abel
    rw [he₁, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε] at hh
    simpa only [mul_assoc] using hh
  have hh := integral_mono hiD.norm (hiN.const_mul (L * ε)) hb₁
  rw [integral_const_mul] at hh
  exact hh

/-- Physical-space smoothing error (219), for an arbitrary probability law. -/
 theorem gaussianSmooth_expectation_error {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (hf : Continuous f) (B L ε : ℝ) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hb : ∀ x, ‖f x‖ ≤ B)
    (hLip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μ] :
    ‖(∫ x, gaussianSmooth f ε x ∂μ) - ∫ x, f x ∂μ‖ ≤
      L * ε * (∫ z : EuclideanSpace ℝ (Fin N), ‖z‖ ∂standardGaussianMeasure N) := by
  have hiF : Integrable f μ := (integrable_const B).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)
  have hiS : Integrable (gaussianSmooth f ε) μ := (integrable_const B).mono'
    (gaussianSmooth_continuous f hf B L ε hL hb hLip).aestronglyMeasurable
    (Eventually.of_forall fun x => gaussianSmooth_norm_bound f hf B ε hb x)
  rw [← integral_sub hiS hiF]
  apply (norm_integral_le_integral_norm _).trans
  have hiD : Integrable (fun x => gaussianSmooth f ε x - f x) μ := by convert! hiS.sub hiF using 1
  have hh := integral_mono hiD.norm (integrable_const _) (gaussianSmooth_pointwise_error f hf B L ε hL hε hb hLip)
  simpa only [integral_const, probReal_univ, one_smul] using hh

end CollisionTail
