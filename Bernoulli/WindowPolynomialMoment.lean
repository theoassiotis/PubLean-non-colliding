module
public import Bernoulli.KarlinMcGregorModel

/-! Uniform integrability of the polynomial endpoint remainder on the
full endpoint window, obtained from the checked Proposition 3.4 moments. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Complex Metric Set Filter
open scoped Topology NNReal
namespace CollisionTail

theorem one_add_norm_pow_bound {E : Type*} [NormedAddCommGroup E]
    (v : E) (p q : ℕ) (hpq : p ≤ q) :
    (1 + ‖v‖) ^ p ≤ 2 ^ p * (1 + ‖v‖ ^ q) := by
  by_cases h : ‖v‖ ≤ 1
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖v‖) (by linarith : 1 + ‖v‖ ≤ 2) p
    have hh' := mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ p) (pow_nonneg (norm_nonneg v) q)
    nlinarith
  · have hn : 1 ≤ ‖v‖ := (lt_of_not_ge h).le
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖v‖) (by linarith : 1 + ‖v‖ ≤ 2 * ‖v‖) p
    have hp := pow_le_pow_right₀ hn hpq
    rw [mul_pow] at hh
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2 : ℝ) ^ p),
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]

namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

theorem window_polynomial_moment {N : ℕ} (x : Fin N → ℕ) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      IntegrableOn (fun y => (1 + ‖stationaryVector M.scales M.family.phase t y‖) ^ p)
        (M.productWindow t) (M.productLaw t x) ∧
      (∫ y in M.productWindow t, (1 + ‖stationaryVector M.scales M.family.phase t y‖) ^ p
        ∂M.productLaw t x) ≤ C := by
  let q := max p 2
  obtain ⟨C, hC, ht⟩ := M.window_moment x (q : ℝ) (by exact_mod_cast (le_max_right p 2))
  refine ⟨2 ^ p * (1 + C), by positivity, ?_⟩
  filter_upwards [ht] with t ht
  let μ := M.windowVectorLaw t x
  have hmass : μ.real univ ≤ 1 := by
    have hh : μ univ ≤ 1 := by
      dsimp [μ, windowVectorLaw]
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ : M.productLaw t x Set.univ = 1)
    exact (ENNReal.toReal_mono (by norm_num) hh).trans_eq (by norm_num)
  have hiq : Integrable (fun v => ‖v‖ ^ q) μ := by simpa only [Real.rpow_natCast] using ht.1
  have hbq : (∫ v, ‖v‖ ^ q ∂μ) ≤ C := by simpa only [Real.rpow_natCast] using ht.2
  have hiUpper : Integrable (fun v => 2 ^ p * (1 + ‖v‖ ^ q)) μ := by
    exact ((integrable_const 1).add hiq).const_mul _
  have hbound (v : EuclideanSpace ℝ (Fin N)) := one_add_norm_pow_bound v p q (le_max_left _ _)
  have hi : Integrable (fun v => (1 + ‖v‖) ^ p) μ :=
    hiUpper.mono' (by fun_prop) (Eventually.of_forall (fun v => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 + ‖v‖) ^ p)] using hbound v))
  have hm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin N) => (1 + ‖v‖) ^ p) μ := by fun_prop
  have hiOn : IntegrableOn (fun y => (1 + ‖stationaryVector M.scales M.family.phase t y‖) ^ p)
      (M.productWindow t) (M.productLaw t x) := by
    exact (integrable_map_measure hm (measurable_of_countable (stationaryVector M.scales M.family.phase t)).aemeasurable).mp hi
  refine ⟨hiOn, ?_⟩
  have he : (∫ y in M.productWindow t, (1 + ‖stationaryVector M.scales M.family.phase t y‖) ^ p
      ∂M.productLaw t x) = ∫ v, (1 + ‖v‖) ^ p ∂μ := by
    exact (integral_map (measurable_of_countable (stationaryVector M.scales M.family.phase t)).aemeasurable hm).symm
  rw [he]
  apply (integral_mono hi hiUpper hbound).trans
  rw [integral_const_mul, integral_add (integrable_const 1) hiq, integral_const, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (by linarith [hmass, hbq]) (by positivity)

end GaussianModel
end CollisionTail
