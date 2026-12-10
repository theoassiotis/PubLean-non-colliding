module
public import Bernoulli.GaussianDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Identification of the Gaussian integral with Mathlib's standard Gaussian
law, including all real moments needed for the polynomial cutoff. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous ProbabilityTheory
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail

 theorem standardGaussianMeasure_charFun {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    charFun (standardGaussianMeasure N) u = Complex.exp (-((‖u‖ : ℝ) : ℂ) ^ 2 / 2) := by
  rw [charFun_apply, integral_standardGaussianMeasure]
  unfold gaussianExpectation
  have he (v : EuclideanSpace ℝ (Fin N)) :
      Complex.exp (((⟪v, u⟫ : ℝ) : ℂ) * I) * ((Real.exp (-‖v‖ ^ 2 / 2) : ℝ) : ℂ) =
      Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2 + I * ((⟪u, v⟫ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm v u]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num : (0 : ℝ) < 1 / 2)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hconst : ((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) ^ ((N : ℂ) / 2) =
      (((2 * Real.pi) ^ ((N : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hpi.le]
    congr 1 <;> push_cast <;> ring
  rw [hconst, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpi]
  have hn : -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 := by ring
  rw [hn, Real.rpow_zero, Complex.ofReal_one, one_mul]
  congr 1
  norm_num [Complex.I_sq]

 theorem standardGaussianMeasure_eq (N : ℕ) :
    standardGaussianMeasure N = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N)) := by
  apply Measure.ext_of_charFun
  ext u
  rw [standardGaussianMeasure_charFun, ProbabilityTheory.charFun_stdGaussian]

 theorem standardGaussian_norm_moment (N : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun v : EuclideanSpace ℝ (Fin N) => ‖v‖ ^ p) (standardGaussianMeasure N) := by
  rw [standardGaussianMeasure_eq]
  have hi := (ProbabilityTheory.IsGaussian.memLp_id
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p) (by simp)).integrable_norm_rpow'
  simpa only [id_eq, ENNReal.toReal_ofReal hp] using hi

 theorem GaussianTest.gaussian_integrable {N : ℕ} {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH : GaussianTest H) : Integrable H (standardGaussianMeasure N) := by
  have hi := standardGaussian_norm_moment N hH.q hH.q_nonneg
  have hiB : Integrable (fun v => hH.C * (1 + ‖v‖ ^ hH.q)) (standardGaussianMeasure N) := by
    convert! ((integrable_const (1 : ℝ)).add hi).const_mul hH.C using 1
  exact hiB.mono' hH.continuous.aestronglyMeasurable (Eventually.of_forall hH.growth)

end CollisionTail
