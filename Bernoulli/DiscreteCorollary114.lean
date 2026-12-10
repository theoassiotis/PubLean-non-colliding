module

public import Bernoulli.DiscreteConditioningLimit
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Corollary 1.14 for the full discrete Bernoulli/geometric model. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous MeasureTheory Filter
open scoped Topology

namespace CollisionTail

theorem Discrete.conditionedPrefixLaw_integral_tendsto (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (T : ℕ) (x : Fin N → ℕ) (hx : StrictMono x)
    [MeasurableSpace (Bernoulli.History (Fin N → ℕ) T)]
    [MeasurableSingletonClass (Bernoulli.History (Fin N → ℕ) T)]
    (F : Bernoulli.History (Fin N → ℕ) T → ℝ) (B : ℝ) (hF : ∀ p, |F p| ≤ B) :
    Tendsto (fun s => ∫ p, F p ∂(E.conditionedPrefixLaw 0 T (s - T) x hx).toMeasure)
      atTop (𝓝 (∫ p, F p ∂(E.doobPathLaw 0 T x hx).toMeasure)) := by
  have hInt (q : PMF (Bernoulli.History (Fin N → ℕ) T)) : Integrable F q.toMeasure :=
    (integrable_const B).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hF p)
  simp_rw [PMF.integral_eq_tsum _ F (hInt _), smul_eq_mul]
  exact probability_mass_bounded_functional _ _ F B
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun s => pmf_toReal_hasSum (E.conditionedPrefixLaw 0 T (s - T) x hx))
    (pmf_toReal_hasSum (E.doobPathLaw 0 T x hx)) (E.conditionedPrefixLaw_atom_tendsto C T x hx) hF

/-- Corollary 1.14 in discrete time: the consistent finite-time Doob law is
the limit of ordinary survival-conditioned independent histories, with the
paper's exact identity for every bounded path functional. -/
theorem Discrete.corollary_1_14_paper (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (T : ℕ) (x : Fin N → ℕ) (hx : StrictMono x)
    [MeasurableSpace (Bernoulli.History (Fin N → ℕ) T)]
    [MeasurableSingletonClass (Bernoulli.History (Fin N → ℕ) T)]
    (F : Bernoulli.History (Fin N → ℕ) T → ℝ) (B : ℝ) (hF : ∀ p, |F p| ≤ B) :
    (∫ p, F p ∂(E.doobPathLaw 0 T x hx).toMeasure) =
      (∫ p, if WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id 0 x p then
        (h E.rate (WeightedPaths.endpoint id x p) / h E.rate x) * F p else 0
        ∂(Mixed.jointPathLaw E.toMixed 0 T x).toMeasure) ∧
    Tendsto (fun s => ∫ p, F p ∂(E.conditionedPrefixLaw 0 T (s - T) x hx).toMeasure)
      atTop (𝓝 (∫ p, F p ∂(E.doobPathLaw 0 T x hx).toMeasure)) :=
  ⟨E.doobPathLaw_integral 0 T x hx F, E.conditionedPrefixLaw_integral_tendsto C T x hx F B hF⟩

end CollisionTail
