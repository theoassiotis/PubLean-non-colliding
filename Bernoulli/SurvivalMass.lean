module

public import Bernoulli.PureBirthKilled
public import Bernoulli.MixedProbability

/-! The collision tail is the total mass of the killed transition kernel.
All infinite endpoint sums are justified by a partition of a normalized law. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped NNReal ENNReal

namespace WeightedPaths

noncomputable def survivalLaw {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (hrow : ∀ r x, ∑' z, ENNReal.ofReal (W r x z) = 1)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (r n : ℕ) (x : S) : PMF Bool :=
  (pathLaw W hW hrow r n x).map (fun p => decide (Survives initial safe id r x p))

theorem sum_eventLaw {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (hrow : ∀ r x, ∑' z, ENNReal.ofReal (W r x z) = 1)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (r n : ℕ) (x : S) :
    (∑' y, eventLaw W hW hrow initial safe r n x y true) =
      survivalLaw W hW hrow initial safe r n x true := by
  simp only [eventLaw_apply_true]
  rw [tsum_comm, survivalLaw, PMF.map_apply]
  apply tsum_congr
  intro p
  by_cases hs : Survives initial safe id r x p
  · simp [term, hs, pathLaw, apply_ite]
    rfl
  · simp [term, hs]

theorem hasSum_toReal_of_sum_eq {S : Type} (a : S → ℝ≥0∞) (b : ℝ≥0∞)
    (he : ∑' y, a y = b) (hb : b ≠ ⊤) : HasSum (fun y => (a y).toReal) b.toReal := by
  have hs : (∑' y, a y) ≠ ⊤ := he ▸ hb
  have h := ENNReal.hasSum_toReal hs
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hs), he] at h
  exact h

end WeightedPaths

namespace Mixed

noncomputable def survivalLaw (E : Environment) {N : ℕ} (r n : ℕ) (x : Config N) : PMF Bool :=
  WeightedPaths.survivalLaw (independentStep E) (independentStep_nonneg E) (independentStep_total E)
    StrictMono (SurvivesStep E) r n x

noncomputable def survivalProbability (E : Environment) {N : ℕ} (r n : ℕ) (x : Config N) : ℝ :=
  (survivalLaw E r n x).toMeasure.real {true}

theorem survivalProbability_bounds (E : Environment) {N : ℕ} (r n : ℕ) (x : Config N) :
    0 ≤ survivalProbability E r n x ∧ survivalProbability E r n x ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem killed_hasSum_survival (E : Environment) {N : ℕ} (r n : ℕ) (x : Config N) :
    HasSum (fun y => killed E r n x y) (survivalProbability E r n x) := by
  have he := WeightedPaths.sum_eventLaw (independentStep E) (independentStep_nonneg E)
    (independentStep_total E) StrictMono (SurvivesStep E) r n x
  have h := WeightedPaths.hasSum_toReal_of_sum_eq _ _ he (PMF.apply_ne_top _ _)
  change HasSum (fun y => (killedEventLaw E r n x y true).toReal)
    (survivalLaw E r n x true).toReal at h
  simpa only [survivalProbability, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
    killedEventLaw_true, ENNReal.toReal_ofReal (killed_nonneg E r n x _)] using h

end Mixed

namespace PureBirth

noncomputable def survivalLaw (E : Environment) {N : ℕ} (t : ℝ≥0) (x : Config N) : Measure Bool :=
  Measure.sum fun n => ENNReal.ofReal (poissonWeight (jointClock E N * t) n) •
    (WeightedPaths.survivalLaw (fun _ => scanStep E) (fun _ => scanStep_nonneg E)
      (fun _ => scanStep_total_ennreal E) StrictMono
      (fun _ z z' => StrictMono z ∧ StrictMono z') 0 n x).toMeasure

instance survivalLaw_isProbabilityMeasure (E : Environment) {N : ℕ} (t : ℝ≥0) (x : Config N) :
    IsProbabilityMeasure (survivalLaw E t x) := by
  constructor
  rw [survivalLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (poissonWeight_nonneg _)
    (poissonWeight_hasSum _).summable, (poissonWeight_hasSum _).tsum_eq, ENNReal.ofReal_one]

noncomputable def survivalProbability (E : Environment) {N : ℕ} (t : ℝ≥0) (x : Config N) : ℝ :=
  (survivalLaw E t x).real {true}

theorem survivalProbability_bounds (E : Environment) {N : ℕ} (t : ℝ≥0) (x : Config N) :
    0 ≤ survivalProbability E t x ∧ survivalProbability E t x ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem killed_hasSum_survival (E : Environment) {N : ℕ} (t : ℝ≥0) (x : Config N) :
    HasSum (fun y => killed E t x y) (survivalProbability E t x) := by
  have he : (∑' y, killedLaw E t x y {true}) = survivalLaw E t x {true} := by
    simp only [killedLaw, survivalLaw, Measure.sum_apply _ (measurableSet_singleton true),
      smul_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true), smul_eq_mul]
    rw [tsum_comm]
    apply tsum_congr
    intro n
    rw [ENNReal.tsum_mul_left]
    congr 1
    exact WeightedPaths.sum_eventLaw (fun _ => scanStep E) (fun _ => scanStep_nonneg E)
      (fun _ => scanStep_total_ennreal E) StrictMono
      (fun _ z z' => StrictMono z ∧ StrictMono z') 0 n x
  exact WeightedPaths.hasSum_toReal_of_sum_eq _ _ he (measure_ne_top _ _)

end PureBirth
