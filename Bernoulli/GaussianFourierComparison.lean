module
public import Bernoulli.GaussianSmoothingError

/-! The Fourier comparison step for an integrable smoothing multiplier.
The theorem applies to actual probability measures, with Fubini justified by
an integrable product majorant. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail

noncomputable def fourierSmoother {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℂ)
    (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∫ u : EuclideanSpace ℝ (Fin N), F u * Complex.exp (I * ((⟪x, u⟫ : ℝ) : ℂ))

 theorem fourierSmoother_expectation {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℂ)
    (hF : Integrable F) (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μ] :
    (∫ x, fourierSmoother F x ∂μ) = ∫ u, F u * charFun μ u := by
  let K (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) : ℂ :=
    F p.2 * Complex.exp (I * ((⟪p.1, p.2⟫ : ℝ) : ℂ))
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      Complex.exp (I * ((⟪p.1, p.2⟫ : ℝ) : ℂ))) := by fun_prop
  have hmajor : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) => (1 : ℝ) * ‖F p.2‖) (μ.prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod hF.norm
  have hi : Integrable K (μ.prod volume) := by
    apply hmajor.mono' (hF.aestronglyMeasurable.comp_snd.mul hcont.aestronglyMeasurable)
    filter_upwards with p
    dsimp [K]
    rw [norm_mul, Complex.norm_exp]
    have hr : (I * ((⟪p.1, p.2⟫ : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [hr, Real.exp_zero, mul_one, one_mul]
  have he (u : EuclideanSpace ℝ (Fin N)) :
      (∫ x, F u * Complex.exp (I * ((⟪x, u⟫ : ℝ) : ℂ)) ∂μ) = F u * charFun μ u := by
    rw [integral_const_mul, charFun_apply]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change Complex.exp (I * ((⟪x, u⟫ : ℝ) : ℂ)) = Complex.exp (((⟪x, u⟫ : ℝ) : ℂ) * I)
      rw [mul_comm I]
  unfold fourierSmoother
  rw [integral_integral_swap hi]
  simp_rw [he]

 theorem fourierSmoother_comparison {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℂ)
    (hF : Integrable F) (μ ν : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ‖(∫ x, fourierSmoother F x ∂μ) - ∫ x, fourierSmoother F x ∂ν‖ ≤
      ∫ u, ‖F u‖ * ‖charFun μ u - charFun ν u‖ := by
  have hInt (P : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure P] :
      Integrable (fun u => F u * charFun P u) := by
    have hmeas : AEStronglyMeasurable (fun u => F u * charFun P u) volume := by
      convert! hF.aestronglyMeasurable.mul (stronglyMeasurable_charFun (μ := P)).aestronglyMeasurable using 1
    apply hF.norm.mono' hmeas
    exact Eventually.of_forall fun u => by
      rw [norm_mul]
      have hh := mul_le_mul_of_nonneg_left (norm_charFun_le_one (μ := P) u) (norm_nonneg (F u))
      simpa only [mul_one] using hh
  rw [fourierSmoother_expectation F hF μ, fourierSmoother_expectation F hF ν,
    ← integral_sub (hInt μ) (hInt ν)]
  simp_rw [← mul_sub]
  apply (norm_integral_le_integral_norm _).trans_eq
  congr 1
  funext u
  exact norm_mul _ _

end CollisionTail
