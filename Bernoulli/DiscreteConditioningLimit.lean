module

public import Bernoulli.DiscreteConditioning
public import Bernoulli.ProbabilityMassConvergence

/-! Long-survival conditioning converges on the entire finite discrete path
space in L1, hence for every bounded measurable path functional. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous MeasureTheory Filter
open scoped ENNReal Topology

namespace CollisionTail

theorem Discrete.conditionedPrefixLaw_toReal (E : Discrete) {N : ℕ} (r n m : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) (p : Bernoulli.History (Fin N → ℕ) n) :
    (E.conditionedPrefixLaw r n m x hx p).toReal =
      if WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p then
        WeightedPaths.weight (Mixed.independentStep E.toMixed) id r x p *
          (Mixed.survivalProbability E.toMixed (r + n) m (WeightedPaths.endpoint id x p) /
            Mixed.survivalProbability E.toMixed r (m + n) x) else 0 := by
  rw [E.conditionedPrefixLaw_apply]
  split_ifs <;> simp only [ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (WeightedPaths.weight_nonneg (Mixed.independentStep E.toMixed)
      (Mixed.independentStep_nonneg E.toMixed) id r x p),
    ENNReal.toReal_ofReal (Mixed.survivalProbability_bounds E.toMixed _ _ _).1,
    ENNReal.toReal_zero, zero_div, mul_div_assoc]

theorem Discrete.conditionedPrefixLaw_atom_tendsto (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (T : ℕ) (x : Fin N → ℕ) (hx : StrictMono x)
    (p : Bernoulli.History (Fin N → ℕ) T) :
    Tendsto (fun s => (E.conditionedPrefixLaw 0 T (s - T) x hx p).toReal) atTop
      (𝓝 ((E.doobPathLaw 0 T x hx p).toReal)) := by
  by_cases hp : WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id 0 x p
  · have hy := (WeightedPaths.survives_iff_updates StrictMono
      (Mixed.SurvivesStep E.toMixed) id 0 x p).mp hp |>.1
    have hl := (E.survival_ratio_tendsto C T x (WeightedPaths.endpoint id x p) hx hy).const_mul
      (WeightedPaths.weight (Mixed.independentStep E.toMixed) id 0 x p)
    have hv : (E.doobPathLaw 0 T x hx p).toReal =
        WeightedPaths.weight (Mixed.independentStep E.toMixed) id 0 x p *
          (h E.rate (WeightedPaths.endpoint id x p) / h E.rate x) := by
      rw [E.doobPathLaw_apply, ite_eq_left hp]
      simp only [ENNReal.toReal_div, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (WeightedPaths.weight_nonneg (Mixed.independentStep E.toMixed)
          (Mixed.independentStep_nonneg E.toMixed) id 0 x p),
        ENNReal.toReal_ofReal (h_pos E.rate E.toSpatial.rate_pos _ hy).le,
        ENNReal.toReal_ofReal (h_pos E.rate E.toSpatial.rate_pos x hx).le, mul_div_assoc]
    rw [hv]
    apply hl.congr'
    filter_upwards [eventually_ge_atTop T] with s hs
    rw [E.conditionedPrefixLaw_toReal, ite_eq_left hp, Nat.zero_add, Nat.sub_add_cancel hs]
  · have hz : (E.doobPathLaw 0 T x hx p).toReal = 0 := by
      rw [E.doobPathLaw_apply, ite_eq_right hp, ENNReal.toReal_zero]
    simp only [hz]
    convert tendsto_const_nhds (x := (0 : ℝ)) using 1
    funext s
    rw [E.conditionedPrefixLaw_toReal, ite_eq_right hp]

theorem Discrete.conditionedPrefixLaw_L1_tendsto (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (T : ℕ) (x : Fin N → ℕ) (hx : StrictMono x) :
    Tendsto (fun s => ∑' p : Bernoulli.History (Fin N → ℕ) T,
      |(E.conditionedPrefixLaw 0 T (s - T) x hx p).toReal -
        (E.doobPathLaw 0 T x hx p).toReal|) atTop (𝓝 0) := by
  exact probability_mass_scheffe _ _ (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) (fun s => pmf_toReal_hasSum (E.conditionedPrefixLaw 0 T (s - T) x hx))
    (pmf_toReal_hasSum (E.doobPathLaw 0 T x hx)) (E.conditionedPrefixLaw_atom_tendsto C T x hx)

end CollisionTail
