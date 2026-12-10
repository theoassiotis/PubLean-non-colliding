module

public import Bernoulli.MixedNoncollision
public import Bernoulli.PathProbability

/-! Normalized independent finite path laws and the mixed killed probability identity. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

open MeasureTheory

namespace Mixed

noncomputable def law (E : Environment) (r x : ℕ) : Measure ℕ :=
  Measure.sum (fun y => ENNReal.ofReal (step E r x y) • Measure.dirac y)

theorem law_isProbabilityMeasure (E : Environment) (r x : ℕ) : IsProbabilityMeasure (law E r x) :=
  (step_hasSum E r x).isProbabilityMeasure_sum_dirac (step_nonneg E r x)

theorem law_singleton (E : Environment) (r x y : ℕ) :
    law E r x {y} = ENNReal.ofReal (step E r x y) := Measure.sum_smul_dirac_singleton

noncomputable def independentLaw (E : Environment) {N : ℕ} (r : ℕ) (x : Config N) :
    Measure (Config N) := Measure.pi (fun i => law E r (x i))

theorem independentLaw_isProbabilityMeasure (E : Environment) {N : ℕ} (r : ℕ) (x : Config N) :
    IsProbabilityMeasure (independentLaw E r x) := by
  let : ∀ i : Fin N, IsProbabilityMeasure (law E r (x i)) := fun i => law_isProbabilityMeasure E r (x i)
  unfold independentLaw
  infer_instance

theorem independentLaw_singleton (E : Environment) {N : ℕ} (r : ℕ) (x y : Config N) :
    independentLaw E r x {y} = ENNReal.ofReal (independentStep E r x y) := by
  let : ∀ i : Fin N, IsProbabilityMeasure (law E r (x i)) := fun i => law_isProbabilityMeasure E r (x i)
  rw [independentLaw, Measure.pi_singleton]
  simp only [law_singleton, independentStep,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => step_nonneg E r _ _)]

noncomputable def jointStepLaw (E : Environment) {N : ℕ} (r : ℕ) (x : Config N) : PMF (Config N) := by
  let := independentLaw_isProbabilityMeasure E r x
  exact (independentLaw E r x).toPMF

theorem jointStepLaw_apply (E : Environment) {N : ℕ} (r : ℕ) (x y : Config N) :
    jointStepLaw E r x y = ENNReal.ofReal (independentStep E r x y) := by
  change independentLaw E r x {y} = _
  exact independentLaw_singleton E r x y

theorem independentStep_total (E : Environment) {N : ℕ} (r : ℕ) (x : Config N) :
    (∑' y, ENNReal.ofReal (independentStep E r x y)) = 1 := by
  simp only [← jointStepLaw_apply E r x]
  exact (jointStepLaw E r x).tsum_coe

theorem independentStep_nonneg (E : Environment) {N : ℕ} (r : ℕ) (x y : Config N) :
    0 ≤ independentStep E r x y := Finset.prod_nonneg (fun _ _ => step_nonneg E r _ _)

/-- The normalized joint law of all independent finite histories. -/
noncomputable def jointPathLaw (E : Environment) {N : ℕ} (r n : ℕ) (x : Config N) :
    PMF (Bernoulli.History (Config N) n) :=
  WeightedPaths.pathLaw (independentStep E) (independentStep_nonneg E) (independentStep_total E) r n x

/-- The probability distribution of the endpoint-and-no-collision event. -/
noncomputable def killedEventLaw (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N) : PMF Bool :=
  WeightedPaths.eventLaw (independentStep E) (independentStep_nonneg E) (independentStep_total E)
    StrictMono (SurvivesStep E) r n x y

theorem killed_nonneg (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N) : 0 ≤ killed E r n x y :=
  tsum_nonneg (fun p => WeightedPaths.term_nonneg (independentStep E) (independentStep_nonneg E)
    StrictMono (SurvivesStep E) id r x y p)

/-- The event probability equals the independently defined total path weight. -/
theorem killedEventLaw_true (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N) :
    killedEventLaw E r n x y true = ENNReal.ofReal (killed E r n x y) := by
  rw [killedEventLaw, WeightedPaths.eventLaw_apply_true]
  symm
  apply ENNReal.ofReal_tsum_of_nonneg
  · intro p
    exact WeightedPaths.term_nonneg (independentStep E) (independentStep_nonneg E)
      StrictMono (SurvivesStep E) id r x y p
  · let B := (∑ i, y i) + 1
    have hB : ∀ i, y i < B := by
      intro i
      have hi : y i ≤ ∑ j, y j := Finset.single_le_sum (fun j _ => Nat.zero_le (y j)) (Finset.mem_univ i)
      dsimp [B]
      omega
    exact (killed_hasSum_bounded E B r n x y hB).summable

/-- Equation (230) as the actual probability under the normalized independent
finite path law, preserving all absolute times and both collision rules. -/
theorem lemma_3_8_probability (E : Environment) {N : ℕ} (r s : ℕ) (hrs : r ≤ s)
    (x y : Config N) (hx : StrictMono x) (hy : StrictMono y) :
    (killedEventLaw E r (s - r) x y).toMeasure.real {true} =
      (Matrix.of fun i j => transition E r s (x i) (y j)).det := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
    killedEventLaw_true, ENNReal.toReal_ofReal (killed_nonneg E r (s - r) x y)]
  simpa only [killedTransition, ite_eq_left hrs] using lemma_3_8 E r s hrs x y hx hy

end Mixed
