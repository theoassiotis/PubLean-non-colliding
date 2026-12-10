module

public import Bernoulli.SpatialHarmonicity
public import Bernoulli.DiscreteDoobLaw

/-! Finite-time continuous path realizations. The contract specifies the
actual independent killed endpoint events, rather than assuming harmonicity.
It allows arbitrary measurable path spaces and all path functionals. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace CollisionTail

theorem endpoint_weight_lintegral {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] (μ : Measure Ω) (X : Ω → S) (hX : Measurable X)
    (A : Set Ω) (hA : MeasurableSet A) (K : S → ℝ≥0∞)
    (hjoint : ∀ y, μ (A ∩ X ⁻¹' {y}) = K y) (f : S → ℝ≥0∞) :
    (∫⁻ ω, if ω ∈ A then f (X ω) else 0 ∂μ) = ∑' y, f y * K y := by
  change (∫⁻ ω, A.indicator (fun ω => f (X ω)) ω ∂μ) = _
  rw [lintegral_indicator hA, ← lintegral_map (measurable_of_countable f) hX, lintegral_countable']
  apply tsum_congr
  intro y
  rw [Measure.map_apply hX (measurableSet_singleton y), Measure.restrict_apply (hX (measurableSet_singleton y)),
    Set.inter_comm, hjoint]

structure Spatial.PathRealization (E : Spatial) {N : ℕ} (T : ℝ≥0) (x : Fin N → ℕ)
    (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  law_probability : IsProbabilityMeasure law
  endpoint : Ω → Fin N → ℕ
  endpoint_measurable : Measurable endpoint
  survives : Set Ω
  survives_measurable : MeasurableSet survives
  ordered : ∀ ω ∈ survives, StrictMono (endpoint ω)
  joint : ∀ y, law (survives ∩ endpoint ⁻¹' {y}) = ENNReal.ofReal (PureBirth.killed E.toPureBirth T x y)

namespace Spatial.PathRealization
variable {E : Spatial} {N : ℕ} {T : ℝ≥0} {x : Fin N → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : E.PathRealization T x Ω)

noncomputable def doobDensity : Ω → ℝ≥0∞ :=
  fun ω => if ω ∈ P.survives then ENNReal.ofReal (h E.rate (P.endpoint ω) / h E.rate x) else 0

theorem doobDensity_measurable : Measurable P.doobDensity := by
  exact ((measurable_of_countable (fun y => ENNReal.ofReal (h E.rate y / h E.rate x))).comp
    P.endpoint_measurable).indicator P.survives_measurable

theorem doobDensity_ne_top (ω : Ω) : P.doobDensity ω ≠ ⊤ := by
  unfold doobDensity
  split_ifs <;> simp

theorem doobDensity_toReal (hx : StrictMono x) (ω : Ω) :
    (P.doobDensity ω).toReal = if ω ∈ P.survives then h E.rate (P.endpoint ω) / h E.rate x else 0 := by
  unfold doobDensity
  split_ifs with hω
  · exact ENNReal.toReal_ofReal (div_nonneg (h_pos E.rate E.rate_pos _ (P.ordered ω hω)).le
      (h_pos E.rate E.rate_pos x hx).le)
  · rfl

theorem doobDensity_lintegral (hx : StrictMono x) : (∫⁻ ω, P.doobDensity ω ∂P.law) = 1 := by
  change (∫⁻ ω, if ω ∈ P.survives then ENNReal.ofReal (h E.rate (P.endpoint ω) / h E.rate x) else 0 ∂P.law) = 1
  rw [endpoint_weight_lintegral P.law P.endpoint P.endpoint_measurable
    P.survives P.survives_measurable _ P.joint (fun y => ENNReal.ofReal (h E.rate y / h E.rate x))]
  simp_rw [ENNReal.ofReal_div_of_pos (h_pos E.rate E.rate_pos x hx), div_eq_mul_inv]
  have he (y : Fin N → ℕ) :
      ENNReal.ofReal (h E.rate y) * (ENNReal.ofReal (h E.rate x))⁻¹ *
        ENNReal.ofReal (PureBirth.killed E.toPureBirth T x y) =
      (ENNReal.ofReal (PureBirth.killed E.toPureBirth T x y) * ENNReal.ofReal (h E.rate y)) *
        (ENNReal.ofReal (h E.rate x))⁻¹ := by ac_rfl
  simp_rw [he]
  rw [ENNReal.tsum_mul_right, E.killed_h_total_ennreal T x hx]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (h_pos E.rate E.rate_pos x hx))
    ENNReal.ofReal_ne_top

noncomputable def doobMeasure : Measure Ω := P.law.withDensity P.doobDensity

theorem doobMeasure_probability (hx : StrictMono x) : IsProbabilityMeasure P.doobMeasure := by
  constructor
  rw [doobMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    P.doobDensity_lintegral hx]

theorem doobDensity_integrable (hx : StrictMono x) : Integrable (fun ω => (P.doobDensity ω).toReal) P.law :=
  integrable_toReal_of_lintegral_ne_top P.doobDensity_measurable.aemeasurable
    (by rw [P.doobDensity_lintegral hx]; simp)

theorem doobDensity_integral (hx : StrictMono x) : (∫ ω, (P.doobDensity ω).toReal ∂P.law) = 1 := by
  rw [integral_toReal P.doobDensity_measurable.aemeasurable
    (Eventually.of_forall fun ω => (P.doobDensity_ne_top ω).lt_top), P.doobDensity_lintegral hx,
    ENNReal.toReal_one]

/-- Exact path-functional h-transform formula on any matching realization of
the independent continuous-time paths. Harmonicity is proved from the kernel. -/
theorem doobMeasure_integral (hx : StrictMono x) (F : Ω → ℝ) :
    (∫ ω, F ω ∂P.doobMeasure) = ∫ ω, if ω ∈ P.survives then
      (h E.rate (P.endpoint ω) / h E.rate x) * F ω else 0 ∂P.law := by
  rw [doobMeasure, integral_withDensity_eq_integral_toReal_smul P.doobDensity_measurable
    (Eventually.of_forall fun ω => (P.doobDensity_ne_top ω).lt_top)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  dsimp only
  rw [P.doobDensity_toReal hx ω]
  split_ifs <;> simp [smul_eq_mul]

end Spatial.PathRealization
end CollisionTail
