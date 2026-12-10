module
public import Bernoulli.GaussianQuantitativeSmoothing

/-! Explicit Gaussian exponential integrability and frequency tails. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail

 theorem gaussian_exp_quarter_integrable (N : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin N) => Real.exp (‖z‖ ^ 2 / 4)) (standardGaussianMeasure N) := by
  rw [standardGaussianMeasure, integrable_withDensity_iff_integrable_smul'
    ((standardGaussianDensity_continuous N).measurable.ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (standardGaussianDensity_pos N _).le, smul_eq_mul]
  have hi := (gaussian_radial_integrable (N := N) (1 / 4) (by norm_num)).const_mul ((2 * Real.pi) ^ (-(N : ℝ) / 2))
  convert! hi using 1
  funext z
  unfold standardGaussianDensity
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

 theorem gaussian_frequency_exponential_bound {N : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε R δ : ℝ) (hε : 0 < ε) (hR : 0 < R)
    (hδ : 0 ≤ δ)
    (hcf : ∀ u : EuclideanSpace ℝ (Fin N), ‖u‖ ≤ R → ‖charFun μ u - charFun ν u‖ ≤ δ) :
    (∫ z : EuclideanSpace ℝ (Fin N), ‖charFun μ (ε⁻¹ • z) - charFun ν (ε⁻¹ • z)‖ ∂standardGaussianMeasure N) ≤
      δ + 2 * Real.exp (-(ε * R) ^ 2 / 4) *
        (∫ z : EuclideanSpace ℝ (Fin N), Real.exp (‖z‖ ^ 2 / 4) ∂standardGaussianMeasure N) := by
  have hεR := mul_pos hε hR
  have hn (z : EuclideanSpace ℝ (Fin N)) : ‖charFun μ (ε⁻¹ • z) - charFun ν (ε⁻¹ • z)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [norm_charFun_le_one (μ := μ) (ε⁻¹ • z), norm_charFun_le_one (μ := ν) (ε⁻¹ • z)])
  have hp (z : EuclideanSpace ℝ (Fin N)) : ‖charFun μ (ε⁻¹ • z) - charFun ν (ε⁻¹ • z)‖ ≤
      δ + (2 * Real.exp (-(ε * R) ^ 2 / 4)) * Real.exp (‖z‖ ^ 2 / 4) := by
    by_cases hz : ‖z‖ ≤ ε * R
    · have hu : ‖ε⁻¹ • z‖ ≤ R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
        have hh := mul_le_mul_of_nonneg_left hz (inv_pos.mpr hε).le
        have he : ε⁻¹ * (ε * R) = R := by field_simp
        rwa [he] at hh
      apply (hcf _ hu).trans
      have hh : 0 ≤ (2 * Real.exp (-(ε * R) ^ 2 / 4)) * Real.exp (‖z‖ ^ 2 / 4) := by positivity
      linarith
    · have hz₁ : (ε * R) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hεR.le (le_of_not_ge hz) 2
      have he : 1 ≤ Real.exp (-(ε * R) ^ 2 / 4) * Real.exp (‖z‖ ^ 2 / 4) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      exact (hn z).trans (by nlinarith)
  have hm (P : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure P] :
      Measurable (fun z : EuclideanSpace ℝ (Fin N) => charFun P (ε⁻¹ • z)) :=
    (stronglyMeasurable_charFun (μ := P)).measurable.comp (by fun_prop)
  have hi : Integrable (fun z : EuclideanSpace ℝ (Fin N) => ‖charFun μ (ε⁻¹ • z) - charFun ν (ε⁻¹ • z)‖) (standardGaussianMeasure N) :=
    (integrable_const (2 : ℝ)).mono' ((hm μ).sub (hm ν)).norm.aestronglyMeasurable (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hn z)
  have hiB : Integrable (fun z : EuclideanSpace ℝ (Fin N) => δ + (2 * Real.exp (-(ε * R) ^ 2 / 4)) * Real.exp (‖z‖ ^ 2 / 4)) (standardGaussianMeasure N) := by
    convert! (integrable_const δ).add ((gaussian_exp_quarter_integrable N).const_mul _) using 1
  apply (integral_mono hi hiB hp).trans_eq
  rw [integral_add (integrable_const δ) ((gaussian_exp_quarter_integrable N).const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]

 theorem compact_gaussian_L1_bound {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (hf : Continuous f) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ v, ‖f v‖ ≤ B) (hs : ∀ v, 2 * A ≤ ‖v‖ → f v = 0) :
    Integrable f ∧ (∫ v, ‖f v‖) ≤ B * Real.exp (2 * A ^ 2) / (2 * Real.pi) ^ (-(N : ℝ) / 2) := by
  let c := (2 * Real.pi) ^ (-(N : ℝ) / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let K := B * Real.exp (2 * A ^ 2) / c
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp (v : EuclideanSpace ℝ (Fin N)) : ‖f v‖ ≤ K * standardGaussianDensity N v := by
    by_cases hv : 2 * A ≤ ‖v‖
    · rw [hs v hv, norm_zero]
      exact mul_nonneg hK (standardGaussianDensity_pos N v).le
    · have he : 1 ≤ Real.exp (2 * A ^ 2) * Real.exp (-‖v‖ ^ 2 / 2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [norm_nonneg v, le_of_not_ge hv])
      have hh := mul_le_mul_of_nonneg_left he hB
      have heq : K * standardGaussianDensity N v = B * (Real.exp (2 * A ^ 2) * Real.exp (-‖v‖ ^ 2 / 2)) := by
        dsimp [K, standardGaussianDensity, c]
        field_simp
      rw [heq]
      exact (hb v).trans (by simpa only [mul_one] using hh)
  have hiB := (standardGaussianDensity_integrable N).const_mul K
  have hi : Integrable f := hiB.mono' hf.aestronglyMeasurable (Eventually.of_forall hp)
  refine ⟨hi, (integral_mono hi.norm hiB hp).trans_eq ?_⟩
  rw [integral_const_mul, standardGaussianDensity_integral, mul_one]

end CollisionTail
