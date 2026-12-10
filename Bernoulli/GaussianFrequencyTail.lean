module
public import Bernoulli.GaussianEndpointLaw

/-! The frequency tail for Gaussian smoothing, controlled by an arbitrary
Gaussian moment. This avoids requiring an unproved exponential tail bound. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail

 theorem gaussian_frequency_tail_bound {N : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε R δ : ℝ) (hε : 0 < ε) (hR : 0 < R)
    (hδ : 0 ≤ δ) (k : ℕ)
    (hcf : ∀ u : EuclideanSpace ℝ (Fin N), ‖u‖ ≤ R → ‖charFun μ u - charFun ν u‖ ≤ δ) :
    (∫ z : EuclideanSpace ℝ (Fin N), ‖charFun μ (ε⁻¹ • z) - charFun ν (ε⁻¹ • z)‖ ∂standardGaussianMeasure N) ≤
      δ + (2 / (ε * R) ^ k) * (∫ z : EuclideanSpace ℝ (Fin N), ‖z‖ ^ k ∂standardGaussianMeasure N) := by
  have hεR : 0 < ε * R := mul_pos hε hR
  have hnorm (z : EuclideanSpace ℝ (Fin N)) : ‖charFun μ (ε⁻¹ • z) - charFun ν (ε⁻¹ • z)‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by linarith [norm_charFun_le_one (μ := μ) (ε⁻¹ • z), norm_charFun_le_one (μ := ν) (ε⁻¹ • z)])
  have hp (z : EuclideanSpace ℝ (Fin N)) : ‖charFun μ (ε⁻¹ • z) - charFun ν (ε⁻¹ • z)‖ ≤
      δ + (2 / (ε * R) ^ k) * ‖z‖ ^ k := by
    by_cases hz : ‖z‖ ≤ ε * R
    · have hu : ‖ε⁻¹ • z‖ ≤ R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
        have hh := mul_le_mul_of_nonneg_left hz (inv_pos.mpr hε).le
        have he : ε⁻¹ * (ε * R) = R := by field_simp
        rwa [he] at hh
      exact (hcf _ hu).trans (by
        have hh : 0 ≤ (2 / (ε * R) ^ k) * ‖z‖ ^ k := by positivity
        linarith)
    · have hh := pow_le_pow_left₀ hεR.le (le_of_not_ge hz) k
      have htwo : 2 ≤ (2 / (ε * R) ^ k) * ‖z‖ ^ k := by
        have hp : 0 < (ε * R) ^ k := pow_pos hεR k
        have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 / (ε * R) ^ k by positivity)
        have he : (2 / (ε * R) ^ k) * (ε * R) ^ k = 2 := by field_simp
        rwa [he] at hmul
      exact (hnorm z).trans (by linarith)
  have hiK : Integrable (fun z : EuclideanSpace ℝ (Fin N) => ‖z‖ ^ k) (standardGaussianMeasure N) := by
    simpa only [Real.rpow_natCast] using standardGaussian_norm_moment N (k : ℝ) (Nat.cast_nonneg k)
  have hm (P : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure P] :
      Measurable (fun z : EuclideanSpace ℝ (Fin N) => charFun P (ε⁻¹ • z)) :=
    (stronglyMeasurable_charFun (μ := P)).measurable.comp (by fun_prop)
  have hi : Integrable (fun z : EuclideanSpace ℝ (Fin N) => ‖charFun μ (ε⁻¹ • z) - charFun ν (ε⁻¹ • z)‖) (standardGaussianMeasure N) :=
    (integrable_const (2 : ℝ)).mono' ((hm μ).sub (hm ν)).norm.aestronglyMeasurable (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hnorm z)
  have hiB : Integrable (fun z : EuclideanSpace ℝ (Fin N) => δ + (2 / (ε * R) ^ k) * ‖z‖ ^ k) (standardGaussianMeasure N) := by
    convert! (integrable_const δ).add (hiK.const_mul (2 / (ε * R) ^ k)) using 1
  apply (integral_mono hi hiB hp).trans_eq
  rw [integral_add (integrable_const δ) (hiK.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]

end CollisionTail
