module

public import Bernoulli.SpatialConditioning

/-! Corollary 1.14 in continuous time, for any realization of the independent
paths with the actual killed marginals and the ordinary Markov formula (7). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace CollisionTail
namespace Spatial.ConditioningRealization
variable {E : Spatial} {N : ℕ} {T : ℝ≥0} {x : Fin N → ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : E.ConditioningRealization T x Ω Ξ)

theorem futureDensity_toReal_tendsto (C : Cesaro E.rate) (hx : StrictMono x) (ω : Ω) :
    Tendsto (fun s => (P.futureDensity s ω).toReal) atTop
      (𝓝 ((P.toPathRealization.doobDensity ω).toReal)) := by
  by_cases hω : ω ∈ P.survives
  · have hl := E.survival_ratio_tendsto C T x (P.endpoint ω) hx (P.ordered ω hω)
    simpa only [futureDensity, hω, ite_true, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (PureBirth.survivalProbability_bounds E.toPureBirth _ _).1,
      P.toPathRealization.doobDensity_toReal hx, ite_true] using hl
  · simp only [futureDensity, hω, ite_false, ENNReal.zero_div, ENNReal.toReal_zero,
      P.toPathRealization.doobDensity_toReal hx]
    exact tendsto_const_nhds

noncomputable def normalizedRealDensity (s : ℝ≥0) (ω : Ω) : ℝ :=
  if T ≤ s then (P.futureDensity s ω).toReal else (P.toPathRealization.doobDensity ω).toReal

theorem normalizedRealDensity_nonneg (s : ℝ≥0) (ω : Ω) : 0 ≤ P.normalizedRealDensity s ω := by
  unfold normalizedRealDensity
  split_ifs <;> exact ENNReal.toReal_nonneg

theorem normalizedRealDensity_integrable (hx : StrictMono x) (s : ℝ≥0) :
    Integrable (P.normalizedRealDensity s) P.law := by
  change Integrable (fun ω => if T ≤ s then (P.futureDensity s ω).toReal else
    (P.toPathRealization.doobDensity ω).toReal) P.law
  by_cases hs : T ≤ s
  · simpa only [hs, ite_true] using P.futureDensity_integrable hx s hs
  · simpa only [hs, ite_false] using P.toPathRealization.doobDensity_integrable hx

theorem normalizedRealDensity_integral (hx : StrictMono x) (s : ℝ≥0) :
    (∫ ω, P.normalizedRealDensity s ω ∂P.law) = 1 := by
  by_cases hs : T ≤ s
  · simpa only [normalizedRealDensity, hs, ite_true] using P.futureDensity_integral hx s hs
  · simpa only [normalizedRealDensity, hs, ite_false] using P.toPathRealization.doobDensity_integral hx

theorem normalizedRealDensity_tendsto (C : Cesaro E.rate) (hx : StrictMono x) (ω : Ω) :
    Tendsto (fun s => P.normalizedRealDensity s ω) atTop
      (𝓝 ((P.toPathRealization.doobDensity ω).toReal)) := by
  apply (P.futureDensity_toReal_tendsto C hx ω).congr'
  filter_upwards [eventually_ge_atTop T] with s hs
  simp only [normalizedRealDensity, hs, ite_true]

theorem density_L1_tendsto (C : Cesaro E.rate) (hx : StrictMono x) :
    Tendsto (fun s => ∫ ω, |P.normalizedRealDensity s ω -
      (P.toPathRealization.doobDensity ω).toReal| ∂P.law) atTop (𝓝 0) := by
  exact density_scheffe P.law P.normalizedRealDensity _ P.normalizedRealDensity_nonneg
    (fun _ => ENNReal.toReal_nonneg) (P.normalizedRealDensity_integrable hx)
    (P.toPathRealization.doobDensity_integrable hx) (P.normalizedRealDensity_integral hx)
    (P.toPathRealization.doobDensity_integral hx) (P.normalizedRealDensity_tendsto C hx)

/-- Convergence for every bounded measurable finite-time path functional,
under ordinary conditioning of the original independent full path law. -/
theorem conditionedLaw_integral_tendsto (C : Cesaro E.rate) (hx : StrictMono x)
    (F : Ω → ℝ) (hFm : Measurable F) (B : ℝ) (hF : ∀ ω, |F ω| ≤ B) :
    Tendsto (fun s => ∫ ω, F ω ∂P.conditionedLaw s) atTop
      (𝓝 (∫ ω, F ω ∂P.toPathRealization.doobMeasure)) := by
  have hl := density_bounded_functional P.law P.normalizedRealDensity
    (fun ω => (P.toPathRealization.doobDensity ω).toReal) F B P.normalizedRealDensity_nonneg
    (fun _ => ENNReal.toReal_nonneg) (P.normalizedRealDensity_integrable hx)
    (P.toPathRealization.doobDensity_integrable hx) (P.normalizedRealDensity_integral hx)
    (P.toPathRealization.doobDensity_integral hx) (P.normalizedRealDensity_tendsto C hx)
    hFm.aestronglyMeasurable hF
  have hv : (∫ ω, (P.toPathRealization.doobDensity ω).toReal * F ω ∂P.law) =
      ∫ ω, F ω ∂P.toPathRealization.doobMeasure := by
    rw [Spatial.PathRealization.doobMeasure, integral_withDensity_eq_integral_toReal_smul
      P.toPathRealization.doobDensity_measurable (Eventually.of_forall fun ω =>
        (P.toPathRealization.doobDensity_ne_top ω).lt_top)]
    simp only [smul_eq_mul]
  rw [hv] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop T] with s hs
  rw [P.conditionedLaw_eq_withDensity s hs, integral_withDensity_eq_integral_toReal_smul
    (P.futureDensity_measurable s) (Eventually.of_forall fun ω => (P.futureDensity_ne_top hx s ω).lt_top)]
  simp only [normalizedRealDensity, hs, ite_true, smul_eq_mul]

end Spatial.ConditioningRealization

/-- The continuous-time Corollary 1.14: a normalized Doob path measure, the
literal h-transform identity, and convergence under ordinary long-survival
conditioning for every bounded measurable path functional. -/
theorem Spatial.corollary_1_14_paper (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (T : ℝ≥0) (x : Fin N → ℕ) (hx : StrictMono x) {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : E.ConditioningRealization T x Ω Ξ)
    (F : Ω → ℝ) (hFm : Measurable F) (B : ℝ) (hF : ∀ ω, |F ω| ≤ B) :
    IsProbabilityMeasure P.toPathRealization.doobMeasure ∧
    (∫ ω, F ω ∂P.toPathRealization.doobMeasure) =
      (∫ ω, if ω ∈ P.survives then (h E.rate (P.endpoint ω) / h E.rate x) * F ω else 0 ∂P.law) ∧
    Tendsto (fun s => ∫ ω, F ω ∂P.conditionedLaw s) atTop
      (𝓝 (∫ ω, F ω ∂P.toPathRealization.doobMeasure)) :=
  ⟨P.toPathRealization.doobMeasure_probability hx, P.toPathRealization.doobMeasure_integral hx F,
    P.conditionedLaw_integral_tendsto C hx F hFm B hF⟩

end CollisionTail
