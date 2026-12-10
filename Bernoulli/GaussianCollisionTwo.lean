module
public import Bernoulli.GaussianCollisionConstant

/-! The first nontrivial GOE normalization: two particles. The difference
of two standard Gaussian coordinates is Gaussian with variance two. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace
namespace CollisionTail

theorem gaussianReal_two_positive_part :
    (∫ x : ℝ, max 0 x ∂gaussianReal 0 2) = 1 / Real.sqrt Real.pi := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 2) := IsGaussian.integrable_id
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 2) := hid
  have ha : Integrable (fun x : ℝ => |x|) (gaussianReal 0 2) := by
    simpa only [id_eq, Real.norm_eq_abs] using hid.norm
  have he : (fun x : ℝ => max 0 x) = fun x => (|x| + x) / 2 := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [max_eq_right hx, abs_of_nonneg hx]; ring
    · rw [max_eq_left (le_of_not_ge hx), abs_of_neg (lt_of_not_ge hx)]; ring
  rw [he, integral_div, integral_add ha hi, integral_id_gaussianReal, add_zero]
  have hm := Saddle.absMoment_eq 1 (1 / 4) (by norm_num)
  norm_num [Saddle.absMoment, Real.rpow_neg_one, Real.Gamma_one] at hm
  have hi : (∫ x : ℝ, |x| ∂gaussianReal 0 2) =
      (Real.sqrt (4 * Real.pi))⁻¹ * 4 := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (2 : ℝ≥0) ≠ 0)]
    have hf : (fun x : ℝ => gaussianPDFReal 0 2 x • |x|) =
        fun x => (Real.sqrt (4 * Real.pi))⁻¹ * (|x| * Real.exp (-((1 / 4 : ℝ) * x ^ 2))) := by
      funext x
      simp only [gaussianPDFReal, NNReal.coe_ofNat, sub_zero, smul_eq_mul]
      rw [show (2 * Real.pi * 2 : ℝ) = 4 * Real.pi by ring,
        show (-x ^ 2 / (2 * 2) : ℝ) = -((1 / 4 : ℝ) * x ^ 2) by ring]
      ring
    rw [hf, integral_const_mul, hm]
  rw [hi, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num
  ring

noncomputable def gaussianGapVector : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-1, 1]

theorem gaussianGapVector_norm_sq : ‖gaussianGapVector‖ ^ 2 = 2 := by
  norm_num [EuclideanSpace.real_norm_sq_eq, gaussianGapVector, Fin.sum_univ_two]

theorem gaussianGapVector_inner (u : EuclideanSpace ℝ (Fin 2)) :
    (innerSL ℝ gaussianGapVector) u = u 1 - u 0 := by
  simp [innerSL_apply_apply, PiLp.inner_apply, gaussianGapVector, Fin.sum_univ_two]
  ring

theorem gaussianGapVector_map :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map (innerSL ℝ gaussianGapVector) = gaussianReal 0 2 := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, gaussianGapVector_norm_sq]
  norm_num

theorem chamberVandermondeReal_two (u : EuclideanSpace ℝ (Fin 2)) :
    chamberVandermondeReal u = max 0 (u 1 - u 0) := by
  have hi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [chamberVandermondeReal, Fin.prod_univ_two, hi0, hi1]

theorem gaussianCollisionConstant_two : gaussianCollisionConstant 2 = 1 / Real.sqrt Real.pi := by
  rw [gaussianCollisionConstant_eq_expectation, standardGaussianMeasure_eq]
  calc
    _ = ∫ u, max 0 ((innerSL ℝ gaussianGapVector) u)
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
      apply integral_congr_ae
      filter_upwards with u
      rw [chamberVandermondeReal_two, gaussianGapVector_inner]
    _ = ∫ x : ℝ, max 0 x
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))).map (innerSL ℝ gaussianGapVector) :=
      (integral_map (by fun_prop) (by fun_prop)).symm
    _ = _ := by rw [gaussianGapVector_map, gaussianReal_two_positive_part]

theorem gaussianCollisionConstant_eq_collisionConstant_of_le_two (N : ℕ) (hN : N ≤ 2) :
    gaussianCollisionConstant N = collisionConstant N := by
  interval_cases N
  · rw [gaussianCollisionConstant_zero, collisionConstant_zero]
  · rw [gaussianCollisionConstant_one, collisionConstant_one]
  · rw [gaussianCollisionConstant_two, collisionConstant_two]

end CollisionTail
