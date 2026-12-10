module

public import Bernoulli.MixedProbability
public import Bernoulli.PathEigenfunction

/-! The single-particle endpoint law of the independently weighted mixed histories. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

open MeasureTheory

namespace Mixed

theorem step_total_ennreal (E : Environment) (r x : ℕ) :
    (∑' z, ENNReal.ofReal (step E r x z)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (step_nonneg E r x) (step_hasSum E r x).summable,
    step_total, ENNReal.ofReal_one]

/-- Probability law of a single particle's complete finite history. -/
noncomputable def singlePathLaw (E : Environment) (r n x : ℕ) : PMF (Bernoulli.History ℕ n) :=
  WeightedPaths.pathLaw (step E) (step_nonneg E) (step_total_ennreal E) r n x

/-- Its endpoint distribution, defined independently of the transition-weight formula. -/
noncomputable def endpointLaw (E : Environment) (r n x : ℕ) : PMF ℕ :=
  (singlePathLaw E r n x).map (WeightedPaths.endpoint id x)

theorem kernel_nonneg (E : Environment) (r n x y : ℕ) : 0 ≤ kernel E r n x y :=
  tsum_nonneg (fun p => WeightedPaths.term_nonneg (step E) (step_nonneg E)
    (fun _ => True) (fun _ _ _ => True) id r x y p)

/-- The endpoint probability is exactly the same kernel used in Lemma 3.8. -/
theorem endpointLaw_apply (E : Environment) (r n x y : ℕ) :
    endpointLaw E r n x y = ENNReal.ofReal (kernel E r n x y) := by
  rw [endpointLaw, PMF.map_apply]
  calc
    _ = ∑' p : Bernoulli.History ℕ n, ENNReal.ofReal
        (WeightedPaths.term (step E) (fun _ => True) (fun _ _ _ => True) id r x y p) := by
      apply tsum_congr
      intro p
      by_cases h : WeightedPaths.endpoint id x p = y
      · simp [WeightedPaths.term, h, WeightedPaths.survives_true r x p,
          singlePathLaw, WeightedPaths.pathLaw]
        rfl
      · simp [WeightedPaths.term, h, Ne.symm h]
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg
      (fun p => WeightedPaths.term_nonneg (step E) (step_nonneg E)
        (fun _ => True) (fun _ _ _ => True) id r x y p)
      (kernel_hasSum_bounded E (y + 1) r n x y (by omega)).summable).symm

/-- An exact measure expression for integration against the endpoint law. -/
theorem endpointLaw_measure_eq (E : Environment) (r n x : ℕ) :
    (endpointLaw E r n x).toMeasure =
      Measure.sum (fun y => ENNReal.ofReal (kernel E r n x y) • Measure.dirac y) := by
  rw [← Measure.sum_smul_dirac (endpointLaw E r n x).toMeasure]
  congr 1
  funext y
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), endpointLaw_apply]

end Mixed
