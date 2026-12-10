module

public import Bernoulli.PhaseProperties

/-! Proposition 2.3 under exactly (A1) and (A2), in both time regimes. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Filter
open scoped Topology NNReal

namespace CollisionTail

noncomputable def Spatial.phaseFamily (E : Spatial) (C : Cesaro E.rate) :
    PhaseFamily (E.scales C) (fun t : ℝ≥0 => (t : ℝ)) where
  phase := E.phase
  jet := E.phaseJet
  holomorphic := E.phase_holomorphic
  iterated := fun t m n _ hw => E.phase_iteratedDeriv t m n hw
  jet_derivative := by
    intro t m n w hw
    apply LogPhase.jet_hasDerivAt
    intro i
    apply LogPhase.denominator_ne_zero
    change w ∈ ball 0 E.bounds.Rminus at hw
    have hn : ‖w‖ < E.bounds.Rminus := by simpa only [mem_ball_iff_norm, sub_zero] using hw
    exact hn.trans_le (E.pole_lower i)
  slope := E.phaseJet_one_zero C
  curvature := E.phaseJet_two_zero C
  norm_bound := fun t m n _ hw => E.phaseJet_bound t m n hw

noncomputable def Discrete.phaseFamily (E : Discrete) (C : Cesaro E.rate) :
    PhaseFamily (E.scales C) (fun t : ℕ => (t : ℝ)) where
  phase := E.phase
  jet := E.phaseJet
  holomorphic := E.phase_holomorphic
  iterated := fun t m n _ hw => E.phase_iteratedDeriv t m n hw
  jet_derivative := by
    intro t m n w hw
    apply LogPhase.jet_hasDerivAt
    intro i
    apply LogPhase.denominator_ne_zero
    change w ∈ ball 0 E.bounds.Rminus at hw
    have hn : ‖w‖ < E.bounds.Rminus := by simpa only [mem_ball_iff_norm, sub_zero] using hw
    cases i with
    | inl k => exact hn.trans_le (E.toSpatial.pole_lower k)
    | inr k => exact hn.trans_le (E.temporalPole_lower k)
  slope := E.phaseJet_one_zero C
  curvature := E.phaseJet_two_zero C
  norm_bound := fun t m n _ hw => E.phaseJet_bound t m n hw

/-- All four parts of Proposition 2.3, continuous time. No limit of spatial
rates or reciprocal-square averages is assumed beyond (A2). -/
theorem Spatial.proposition_2_3 (E : Spatial) (C : Cesaro E.rate) :
    PhaseProperties (E.scales C) E.phase := by
  apply (E.phaseFamily C).proposition_2_3 (E.mean_tendsto C) 1 (by norm_num)
  intro t
  simp only [one_mul, Spatial.scales, le_refl]

/-- All four parts of Proposition 2.3, arbitrary Bernoulli/geometric schedule. -/
theorem Discrete.proposition_2_3 (E : Discrete) (C : Cesaro E.rate) :
    PhaseProperties (E.scales C) E.phase := by
  apply (E.phaseFamily C).proposition_2_3 E.meanSum_tendsto
    (min E.bounds.L E.bounds.U⁻¹) (lt_min E.bounds.L_pos (inv_pos.mpr E.bounds.U_pos))
  intro t
  simpa only [Discrete.scales, mul_comm] using E.meanSum_lower t

end CollisionTail
