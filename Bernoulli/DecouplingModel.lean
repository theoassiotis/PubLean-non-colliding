module
public import Bernoulli.ComplementIntegralBound
public import Bernoulli.LocalMomentEstimates
public import Bernoulli.SaddleAsymptotics

/-! Common inputs for the continuous- and discrete-time proofs of Proposition
2.11. The probability is the previously constructed path-defined kernel. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

theorem SpliceAnalyticData.small_mem_domain {E : Spatial} {Ω : Set ℂ} {f : ℂ → ℂ}
    (A : SpliceAnalyticData E Ω f) {z : ℂ} (hz : z ∈ ball 0 E.bounds.Rtwo) : z ∈ Ω := by
  have hl := PhaseFamily.small_mem_large E.bounds hz
  have hn : ‖z‖ < E.bounds.Rminus := by simpa only [mem_ball_iff_norm, sub_zero] using hl
  have hr := (Complex.abs_re_le_norm z).trans_lt hn
  have hmin₁ : E.bounds.Rminus ≤ E.bounds.L := min_le_left _ _
  have hmin₂ : E.bounds.Rminus ≤ E.bounds.U⁻¹ := min_le_right _ _
  exact A.contains_strip z (by linarith [(abs_lt.mp hr).1]) ((abs_lt.mp hr).2.trans_le hmin₁)

structure DecouplingModel (T : Type) [SemilatticeSup T] [Nonempty T] where
  scales : ScaleData T
  domain : Set ℂ
  phase : T → ℕ → ℂ → ℂ
  weight : T → ℕ → ℂ → ℂ
  probability : T → ℕ → ℕ → ℝ
  mean_tendsto : Tendsto scales.mean atTop atTop
  saddle_properties : SaddleProperties scales phase
  splice_properties : SpliceProperties scales phase domain
  analytic : ∀ t m, SpliceAnalyticData scales.spatial domain (phase t m)
  exp_phase : ∀ t m z, z ∈ domain → Complex.exp (phase t m z) = weight t m z
  weight_continuous : ∀ t m u θ (C : SpliceCertificate scales.spatial domain (phase t m) u θ),
    ContinuousOn (weight t m) C.admissibleCurve.curve.trace
  probability_nonneg : ∀ t x m, 0 ≤ probability t x m
  contour : ∀ t m u θ (C : SpliceCertificate scales.spatial domain (phase t m) u θ) (x : ℕ),
    (probability t x m : ℂ) = -1 / ((scales.spatial.rate m : ℂ) * 2 * Real.pi * I) *
      C.admissibleCurve.curve.integral (fun z => rho scales.spatial.rate x z * weight t m z)

noncomputable def Spatial.decouplingModel (E : Spatial) (C : Cesaro E.rate) : DecouplingModel ℝ≥0 where
  scales := E.scales C
  domain := E.descentDomain
  phase := E.phase
  weight := E.phaseWeight
  probability := PureBirth.kernel E.toPureBirth
  mean_tendsto := E.mean_tendsto C
  saddle_properties := E.saddleProperties C
  splice_properties := E.corollary_2_9 C
  analytic := E.spliceAnalyticData
  exp_phase := E.exp_phase_on_domain
  weight_continuous := fun t m _ _ D => E.phaseWeight_continuousOn t m D
  probability_nonneg := fun _ _ _ => ENNReal.toReal_nonneg
  contour := fun t m _ _ D x => E.proposition_2_1_contour D.admissibleCurve t x m

noncomputable def Discrete.decouplingModel (E : Discrete) (C : Cesaro E.rate) : DecouplingModel ℕ where
  scales := E.scales C
  domain := E.descentDomain
  phase := E.phase
  weight := E.phaseWeight
  probability := fun t x m => Mixed.kernel E.toMixed 0 t x m
  mean_tendsto := E.meanSum_tendsto
  saddle_properties := E.saddleProperties C
  splice_properties := E.corollary_2_9 C
  analytic := E.spliceAnalyticData
  exp_phase := E.exp_phase_on_domain
  weight_continuous := fun t m _ _ D => E.phaseWeight_continuousOn t m D
  probability_nonneg := fun t x m => Mixed.kernel_nonneg E.toMixed 0 t x m
  contour := by
    intro t m u θ D x
    rw [E.contour_representation D.admissibleCurve, Contour.ClosedCurve.kernel_paper]
    rfl

theorem DecouplingModel.small_holomorphic {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (t : T) (m : ℕ) :
    DifferentiableOn ℂ (M.phase t m) (ball 0 M.scales.spatial.bounds.Rtwo) :=
  (M.analytic t m).holomorphic.mono (fun _ hz => PhaseFamily.small_mem_large _ hz)

end CollisionTail
