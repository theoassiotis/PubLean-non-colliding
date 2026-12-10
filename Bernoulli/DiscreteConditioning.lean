module

public import Bernoulli.DiscreteConsistency
public import Bernoulli.SurvivalPrefix

/-! Genuine survival-conditioned path laws and their finite-prefix masses. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous MeasureTheory
open scoped ENNReal

namespace CollisionTail

theorem Discrete.survivalMass_eq_probability (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) :
    WeightedPaths.survivalMass (Mixed.independentStep E.toMixed) StrictMono
      (Mixed.SurvivesStep E.toMixed) r n x = ENNReal.ofReal (Mixed.survivalProbability E.toMixed r n x) := by
  rw [Mixed.survivalProbability, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [Mixed.survivalLaw, WeightedPaths.survivalLaw, PMF.map_apply]
  apply tsum_congr
  intro p
  by_cases hs : WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p
  · simp [WeightedPaths.harmonicWeight, WeightedPaths.pathLaw, hs]
    rfl
  · simp [WeightedPaths.harmonicWeight, hs]

theorem Discrete.survival_probability_pos (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) : 0 < Mixed.survivalProbability E.toMixed r n x := by
  apply ENNReal.ofReal_ne_zero_iff.mp
  rw [← E.survivalMass_eq_probability r n x]
  exact WeightedPaths.survivalMass_ne_zero_of_harmonic_total
    (Mixed.independentStep E.toMixed) StrictMono (Mixed.SurvivesStep E.toMixed)
    (fun y => ENNReal.ofReal (h E.rate y)) r n x
    (ENNReal.ofReal_ne_zero_iff.mpr (h_pos E.rate E.toSpatial.rate_pos x hx))
    (E.harmonic_path_total r n x hx)

noncomputable def Discrete.conditionedPathLaw (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) : PMF (Bernoulli.History (Fin N → ℕ) n) :=
  PMF.normalize (fun p => WeightedPaths.harmonicWeight (Mixed.independentStep E.toMixed)
    StrictMono (Mixed.SurvivesStep E.toMixed) (fun _ => 1) r x p)
    (by
      rw [← WeightedPaths.survivalMass, E.survivalMass_eq_probability]
      exact ENNReal.ofReal_ne_zero_iff.mpr (E.survival_probability_pos r n x hx))
    (by rw [← WeightedPaths.survivalMass, E.survivalMass_eq_probability]; exact ENNReal.ofReal_ne_top)

theorem Discrete.conditionedPathLaw_apply (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) (p : Bernoulli.History (Fin N → ℕ) n) :
    E.conditionedPathLaw r n x hx p =
      (if WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p then
        ENNReal.ofReal (WeightedPaths.weight (Mixed.independentStep E.toMixed) id r x p) else 0) /
          ENNReal.ofReal (Mixed.survivalProbability E.toMixed r n x) := by
  rw [conditionedPathLaw, PMF.normalize_apply, ← WeightedPaths.survivalMass, E.survivalMass_eq_probability]
  unfold WeightedPaths.harmonicWeight
  simp only [mul_one, div_eq_mul_inv]

noncomputable def Discrete.conditionedPrefixLaw (E : Discrete) {N : ℕ} (r n m : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) : PMF (Bernoulli.History (Fin N → ℕ) n) :=
  (E.conditionedPathLaw r (m + n) x hx).map (WeightedPaths.prefixHistory n m)

/-- Equation (7), with the future survival probability evaluated at the
absolute starting time r+n and with an actual conditioned-history marginal. -/
theorem Discrete.conditionedPrefixLaw_apply (E : Discrete) {N : ℕ} (r n m : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) (p : Bernoulli.History (Fin N → ℕ) n) :
    E.conditionedPrefixLaw r n m x hx p =
      (if WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p then
        ENNReal.ofReal (WeightedPaths.weight (Mixed.independentStep E.toMixed) id r x p) *
          ENNReal.ofReal (Mixed.survivalProbability E.toMixed (r + n) m (WeightedPaths.endpoint id x p))
        else 0) / ENNReal.ofReal (Mixed.survivalProbability E.toMixed r (m + n) x) := by
  change ((E.conditionedPathLaw r (m + n) x hx).map (WeightedPaths.prefixHistory n m)) p = _
  rw [PMF.map_apply, WeightedPaths.sum_prefix_fiber]
  change (∑' q : Bernoulli.History (Fin N → ℕ) m,
    WeightedPaths.harmonicWeight (Mixed.independentStep E.toMixed) StrictMono
      (Mixed.SurvivesStep E.toMixed) (fun _ => 1) r x (WeightedPaths.append p q) *
        (WeightedPaths.survivalMass (Mixed.independentStep E.toMixed) StrictMono
          (Mixed.SurvivesStep E.toMixed) r (m + n) x)⁻¹) = _
  rw [ENNReal.tsum_mul_right, WeightedPaths.survivalWeight_sum_append
    (Mixed.independentStep E.toMixed) (Mixed.independentStep_nonneg E.toMixed)
    StrictMono (Mixed.SurvivesStep E.toMixed) (fun _ _ _ h => h.1)]
  simp only [E.survivalMass_eq_probability, div_eq_mul_inv]

theorem Discrete.survivalEvent_measure (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ)
    [MeasurableSpace (Bernoulli.History (Fin N → ℕ) n)]
    [MeasurableSingletonClass (Bernoulli.History (Fin N → ℕ) n)] :
    (Mixed.jointPathLaw E.toMixed r n x).toMeasure
      {p | WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p} =
      ENNReal.ofReal (Mixed.survivalProbability E.toMixed r n x) := by
  rw [PMF.toMeasure_apply _ (Set.to_countable _).measurableSet,
    ← E.survivalMass_eq_probability r n x]
  apply tsum_congr
  intro p
  by_cases hs : WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p
  · simp only [Set.indicator, Set.mem_ofPred_eq, hs, ite_true,
      WeightedPaths.harmonicWeight, mul_one]
    rfl
  · simp [hs, WeightedPaths.harmonicWeight]

/-- The constructed law is ordinary conditioning of the independent path
measure on survival, not just a formally normalized family of weights. -/
theorem Discrete.conditionedPathLaw_eq_cond (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x)
    [MeasurableSpace (Bernoulli.History (Fin N → ℕ) n)]
    [MeasurableSingletonClass (Bernoulli.History (Fin N → ℕ) n)] :
    (E.conditionedPathLaw r n x hx).toMeasure =
      ProbabilityTheory.cond (Mixed.jointPathLaw E.toMixed r n x).toMeasure
        {p | WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p} := by
  apply Measure.ext_of_singleton
  intro p
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p),
    E.conditionedPathLaw_apply, ProbabilityTheory.cond_apply' (measurableSet_singleton p),
    E.survivalEvent_measure]
  by_cases hs : WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p
  · have he : {q : Bernoulli.History (Fin N → ℕ) n | WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x q} ∩ {p} = {p} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨And.right, by rintro rfl; exact ⟨hs, rfl⟩⟩
    rw [he, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), ite_eq_left hs]
    change _ / _ = _⁻¹ * ENNReal.ofReal (WeightedPaths.weight (Mixed.independentStep E.toMixed) id r x p)
    simp only [div_eq_mul_inv, mul_comm]
  · have he : {q : Bernoulli.History (Fin N → ℕ) n | WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x q} ∩ {p} = ∅ := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      exact ⟨fun h => hs (h.2 ▸ h.1), False.elim⟩
    simp [he, hs]

end CollisionTail
