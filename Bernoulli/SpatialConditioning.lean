module

public import Bernoulli.SpatialDoobLaw
public import Bernoulli.DensityConvergence

/-! A continuous-time path realization with the ordinary killed Markov
survival identity (7). The full-space conditioned measure is pushed forward
to the finite-time path space; no h-harmonicity is assumed in the contract. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace CollisionTail

theorem Spatial.survival_probability_pos (E : Spatial) {N : ℕ} (t : ℝ≥0)
    (x : Fin N → ℕ) (hx : StrictMono x) : 0 < PureBirth.survivalProbability E.toPureBirth t x := by
  by_contra hn
  have hs := PureBirth.killed_hasSum_survival E.toPureBirth t x
  have he := ENNReal.ofReal_tsum_of_nonneg (fun y =>
    (show 0 ≤ PureBirth.killed E.toPureBirth t x y from measureReal_nonneg)) hs.summable
  rw [hs.tsum_eq, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hn)] at he
  have hz : ∀ y, ENNReal.ofReal (PureBirth.killed E.toPureBirth t x y) = 0 := tsum_eq_zero_iff.mp he.symm
  have hall : (∑' y, ENNReal.ofReal (PureBirth.killed E.toPureBirth t x y) * ENNReal.ofReal (h E.rate y)) = 0 := by
    simp [hz]
  exact (ENNReal.ofReal_ne_zero_iff.mpr (h_pos E.rate E.rate_pos x hx))
    ((E.killed_h_total_ennreal t x hx).symm.trans hall)

structure Spatial.ConditioningRealization (E : Spatial) {N : ℕ} (T : ℝ≥0) (x : Fin N → ℕ)
    (Ω Ξ : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ] extends E.PathRealization T x Ω where
  fullLaw : Measure Ξ
  full_probability : IsProbabilityMeasure fullLaw
  projection : Ξ → Ω
  projection_measurable : Measurable projection
  prefix_law : law = fullLaw.map projection
  futureSurvives : ℝ≥0 → Set Ξ
  future_measurable : ∀ s, MeasurableSet (futureSurvives s)
  future_mass : ∀ s, T ≤ s → fullLaw (futureSurvives s) = ENNReal.ofReal (PureBirth.survivalProbability E.toPureBirth s x)
  markov_survival : ∀ s, T ≤ s → ∀ B : Set Ω, MeasurableSet B →
    fullLaw (futureSurvives s ∩ projection ⁻¹' B) =
      ∫⁻ ω in B, if ω ∈ survives then ENNReal.ofReal
        (PureBirth.survivalProbability E.toPureBirth (s - T) (endpoint ω)) else 0 ∂law

namespace Spatial.ConditioningRealization
variable {E : Spatial} {N : ℕ} {T : ℝ≥0} {x : Fin N → ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : E.ConditioningRealization T x Ω Ξ)

noncomputable def conditionedLaw (s : ℝ≥0) : Measure Ω :=
  (ProbabilityTheory.cond P.fullLaw (P.futureSurvives s)).map P.projection

theorem conditionedLaw_probability (hx : StrictMono x) (s : ℝ≥0) (hs : T ≤ s) :
    IsProbabilityMeasure (P.conditionedLaw s) := by
  let := P.full_probability
  have hn : P.fullLaw (P.futureSurvives s) ≠ 0 := by
    rw [P.future_mass s hs]
    exact ENNReal.ofReal_ne_zero_iff.mpr (E.survival_probability_pos s x hx)
  let := ProbabilityTheory.cond_isProbabilityMeasure (μ := P.fullLaw) hn
  change IsProbabilityMeasure ((ProbabilityTheory.cond P.fullLaw (P.futureSurvives s)).map P.projection)
  infer_instance

noncomputable def futureDensity (s : ℝ≥0) : Ω → ℝ≥0∞ := fun ω =>
  (if ω ∈ P.survives then ENNReal.ofReal
    (PureBirth.survivalProbability E.toPureBirth (s - T) (P.endpoint ω)) else 0) /
      ENNReal.ofReal (PureBirth.survivalProbability E.toPureBirth s x)

theorem futureDensity_measurable (s : ℝ≥0) : Measurable (P.futureDensity s) := by
  exact (((measurable_of_countable (fun y => ENNReal.ofReal
    (PureBirth.survivalProbability E.toPureBirth (s - T) y))).comp P.endpoint_measurable).indicator
      P.survives_measurable).div_const _

theorem futureDensity_ne_top (hx : StrictMono x) (s : ℝ≥0) (ω : Ω) : P.futureDensity s ω ≠ ⊤ := by
  unfold futureDensity
  apply ENNReal.div_ne_top
  · split_ifs <;> simp
  · exact ENNReal.ofReal_ne_zero_iff.mpr (E.survival_probability_pos s x hx)

/-- The ordinary survival-conditioned law satisfies the finite-horizon
Radon--Nikodym formula (7), on the entire path sigma field. -/
theorem conditionedLaw_eq_withDensity (s : ℝ≥0) (hs : T ≤ s) :
    P.conditionedLaw s = P.law.withDensity (P.futureDensity s) := by
  apply Measure.ext
  intro B hB
  rw [conditionedLaw, Measure.map_apply P.projection_measurable hB,
    ProbabilityTheory.cond_apply' (P.projection_measurable hB), P.future_mass s hs,
    P.markov_survival s hs B hB, withDensity_apply _ hB]
  change _ = ∫⁻ ω in B, (if ω ∈ P.survives then ENNReal.ofReal
    (PureBirth.survivalProbability E.toPureBirth (s - T) (P.endpoint ω)) else 0) *
      (ENNReal.ofReal (PureBirth.survivalProbability E.toPureBirth s x))⁻¹ ∂P.law
  have hm : Measurable (fun ω => if ω ∈ P.survives then ENNReal.ofReal
      (PureBirth.survivalProbability E.toPureBirth (s - T) (P.endpoint ω)) else 0) := by
    exact (((measurable_of_countable (fun y => ENNReal.ofReal
      (PureBirth.survivalProbability E.toPureBirth (s - T) y))).comp P.endpoint_measurable).indicator
        P.survives_measurable)
  rw [lintegral_mul_const _ hm, mul_comm]

theorem futureDensity_lintegral (hx : StrictMono x) (s : ℝ≥0) (hs : T ≤ s) :
    (∫⁻ ω, P.futureDensity s ω ∂P.law) = 1 := by
  let := P.conditionedLaw_probability hx s hs
  have he := measure_univ (μ := P.conditionedLaw s)
  rw [P.conditionedLaw_eq_withDensity s hs, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at he
  exact he

theorem futureDensity_integrable (hx : StrictMono x) (s : ℝ≥0) (hs : T ≤ s) :
    Integrable (fun ω => (P.futureDensity s ω).toReal) P.law :=
  integrable_toReal_of_lintegral_ne_top (P.futureDensity_measurable s).aemeasurable
    (by rw [P.futureDensity_lintegral hx s hs]; simp)

theorem futureDensity_integral (hx : StrictMono x) (s : ℝ≥0) (hs : T ≤ s) :
    (∫ ω, (P.futureDensity s ω).toReal ∂P.law) = 1 := by
  rw [integral_toReal (P.futureDensity_measurable s).aemeasurable
    (Eventually.of_forall fun ω => (P.futureDensity_ne_top hx s ω).lt_top),
    P.futureDensity_lintegral hx s hs, ENNReal.toReal_one]

end Spatial.ConditioningRealization
end CollisionTail
