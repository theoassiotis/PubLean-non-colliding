module

public import Bernoulli.DiscreteHarmonicity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exact h-transform formula for every functional of a finite discrete
history. The measure is normalized by the proved killed-kernel harmonicity. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous MeasureTheory
open scoped ENNReal

namespace Bernoulli

instance historyCountable (S : Type) [Countable S] : (n : ℕ) → Countable (History S n)
  | 0 => inferInstanceAs (Countable Unit)
  | n + 1 => by
    let := historyCountable S n
    exact inferInstanceAs (Countable (S × History S n))

end Bernoulli

namespace CollisionTail

noncomputable def Discrete.doobPathDensity (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (p : Bernoulli.History (Fin N → ℕ) n) : ℝ≥0∞ :=
  if WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p then
    ENNReal.ofReal (h E.rate (WeightedPaths.endpoint id x p) / h E.rate x) else 0

theorem Discrete.doobPathLaw_apply_density (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) (p : Bernoulli.History (Fin N → ℕ) n) :
    E.doobPathLaw r n x hx p = E.doobPathDensity r n x p * Mixed.jointPathLaw E.toMixed r n x p := by
  rw [E.doobPathLaw_apply]
  change _ = E.doobPathDensity r n x p *
    ENNReal.ofReal (WeightedPaths.weight (Mixed.independentStep E.toMixed) id r x p)
  unfold doobPathDensity
  split_ifs
  · rw [ENNReal.ofReal_div_of_pos (h_pos E.rate E.toSpatial.rate_pos x hx)]
    simp only [div_eq_mul_inv]
    ac_rfl
  · simp

theorem Discrete.doobPathDensity_toReal (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) (p : Bernoulli.History (Fin N → ℕ) n) :
    (E.doobPathDensity r n x p).toReal =
      if WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p then
        h E.rate (WeightedPaths.endpoint id x p) / h E.rate x else 0 := by
  unfold doobPathDensity
  split_ifs with hs
  · have hy := (WeightedPaths.survives_iff_updates StrictMono
      (Mixed.SurvivesStep E.toMixed) id r x p).mp hs |>.1
    exact ENNReal.toReal_ofReal (div_nonneg
      (h_pos E.rate E.toSpatial.rate_pos _ hy).le (h_pos E.rate E.toSpatial.rate_pos x hx).le)
  · rfl

theorem Discrete.doobPathDensity_ne_top (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (p : Bernoulli.History (Fin N → ℕ) n) :
    E.doobPathDensity r n x p ≠ ⊤ := by
  unfold doobPathDensity
  split_ifs <;> simp

/-- The endpoint marginal is exactly the killed transition times the h ratio. -/
theorem Discrete.doobPathLaw_endpoint (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) (y : Fin N → ℕ) :
    ((E.doobPathLaw r n x hx).map (WeightedPaths.endpoint id x)) y =
      ENNReal.ofReal (Mixed.killed E.toMixed r n x y) *
        ENNReal.ofReal (h E.rate y) / ENNReal.ofReal (h E.rate x) := by
  classical
  rw [PMF.map_apply]
  change (∑' p : Bernoulli.History (Fin N → ℕ) n,
    @ite ℝ≥0∞ (y = WeightedPaths.endpoint id x p) (Classical.propDecidable _)
      (E.doobPathLaw r n x hx p) 0) = _
  have he (p : Bernoulli.History (Fin N → ℕ) n) :
      (@ite ℝ≥0∞ (y = WeightedPaths.endpoint id x p) (Classical.propDecidable _)
        (E.doobPathLaw r n x hx p) 0) =
        ENNReal.ofReal (WeightedPaths.term (Mixed.independentStep E.toMixed) StrictMono
          (Mixed.SurvivesStep E.toMixed) id r x y p) *
            ENNReal.ofReal (h E.rate y) / ENNReal.ofReal (h E.rate x) := by
    rw [E.doobPathLaw_apply]
    by_cases hp : WeightedPaths.endpoint id x p = y
    · simp only [hp, WeightedPaths.term, eq_self, true_and, ite_true]
      split_ifs <;> simp
    · simp [hp, Ne.symm hp, WeightedPaths.term]
  simp_rw [he, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
  have hk := WeightedPaths.eventLaw_apply_true (Mixed.independentStep E.toMixed)
    (Mixed.independentStep_nonneg E.toMixed) (Mixed.independentStep_total E.toMixed)
    StrictMono (Mixed.SurvivesStep E.toMixed) r n x y
  change Mixed.killedEventLaw E.toMixed r n x y true = _ at hk
  rw [← hk, Mixed.killedEventLaw_true]

/-- Equality of measures on the whole finite path space, not just equality
of endpoint probabilities. Any measurable singleton structure is allowed. -/
theorem Discrete.doobPathLaw_eq_withDensity (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x)
    [MeasurableSpace (Bernoulli.History (Fin N → ℕ) n)]
    [MeasurableSingletonClass (Bernoulli.History (Fin N → ℕ) n)] :
    (E.doobPathLaw r n x hx).toMeasure =
      (Mixed.jointPathLaw E.toMixed r n x).toMeasure.withDensity (E.doobPathDensity r n x) := by
  apply Measure.ext_of_singleton
  intro p
  rw [withDensity_apply _ (measurableSet_singleton p), lintegral_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p)]
  exact E.doobPathLaw_apply_density r n x hx p

/-- The paper's bounded path-functional h-transform identity, on finite
discrete histories. In fact the Bochner integral identity holds for every F.
Identification with the long-survival conditioning limit is a separate step. -/
theorem Discrete.doobPathLaw_integral (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x)
    [MeasurableSpace (Bernoulli.History (Fin N → ℕ) n)]
    [MeasurableSingletonClass (Bernoulli.History (Fin N → ℕ) n)]
    (F : Bernoulli.History (Fin N → ℕ) n → ℝ) :
    (∫ p, F p ∂(E.doobPathLaw r n x hx).toMeasure) =
      ∫ p, if WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p then
        (h E.rate (WeightedPaths.endpoint id x p) / h E.rate x) * F p else 0
        ∂(Mixed.jointPathLaw E.toMixed r n x).toMeasure := by
  rw [E.doobPathLaw_eq_withDensity r n x hx,
    integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _)
      (Filter.Eventually.of_forall fun p => (E.doobPathDensity_ne_top r n x p).lt_top)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  dsimp only
  rw [E.doobPathDensity_toReal r n x hx p]
  split_ifs <;> simp [smul_eq_mul]

end CollisionTail
