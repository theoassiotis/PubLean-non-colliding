module

public import Bernoulli.StationaryPoint
public import Bernoulli.PhaseRegimes

/-! Proposition 2.4, equations (77)--(78), in both time regimes under (A1)/(A2). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Filter
open scoped Topology NNReal

namespace CollisionTail

/-- The unique minimum-modulus point, or zero when it is not uniquely defined. -/
noncomputable def Spatial.stationaryPoint (E : Spatial) (t : ℝ≥0) (m : ℕ) : ℂ :=
  Stationary.selectedZero (iteratedDeriv 1 (E.phase t m))

noncomputable def Discrete.stationaryPoint (E : Discrete) (t m : ℕ) : ℂ :=
  Stationary.selectedZero (iteratedDeriv 1 (E.phase t m))

/-- The paper's normalized U, with the fallback in Definition 1.18. -/
noncomputable def Spatial.stationaryShift (E : Spatial) (C : Cesaro E.rate)
    (t : ℝ≥0) (m : ℕ) : ℂ := CollisionTail.stationaryShift (E.scales C) E.phase t m

noncomputable def Discrete.stationaryShift (E : Discrete) (C : Cesaro E.rate)
    (t m : ℕ) : ℂ := CollisionTail.stationaryShift (E.scales C) E.phase t m

/-- Proposition 2.4, continuous time, with a genuinely global unique minimizer
and an endpoint-independent quadratic error constant. -/
theorem Spatial.proposition_2_4 (E : Spatial) (C : Cesaro E.rate) :
    StationaryProperties (E.scales C) E.phase := by
  apply (E.phaseFamily C).proposition_2_4 (E.mean_tendsto C) 1 (by norm_num)
  · intro t
    simp only [one_mul, Spatial.scales, le_refl]
  · intro t m x
    exact LogPhase.jet_im_ofReal (-(t : ℝ)) (fun k : Fin (m + 1) => E.rate k) (fun _ => -1) 0 x

/-- Proposition 2.4, arbitrary mixed Bernoulli/geometric schedules. -/
theorem Discrete.proposition_2_4 (E : Discrete) (C : Cesaro E.rate) :
    StationaryProperties (E.scales C) E.phase := by
  apply (E.phaseFamily C).proposition_2_4 E.meanSum_tendsto
    (min E.bounds.L E.bounds.U⁻¹) (lt_min E.bounds.L_pos (inv_pos.mpr E.bounds.U_pos))
  · intro t
    simpa only [Discrete.scales, mul_comm] using E.meanSum_lower t
  · intro t m x
    exact LogPhase.jet_im_ofReal 0
      (Sum.elim (fun k : Fin (m + 1) => E.rate k) (fun k : Fin t => E.temporalPole k))
      (Sum.elim (fun _ : Fin (m + 1) => -1) (fun k : Fin t => E.temporalWeight k)) 0 x

theorem Spatial.stationaryPoint_real_eventually (E : Spatial) (C : Cesaro E.rate) :
    ∀ᶠ t in atTop, ∀ m : ℕ, (E.scales C).inWindow t m → (E.stationaryPoint t m).im = 0 := by
  obtain ⟨_, _, _, _, _, ht⟩ := E.proposition_2_4 C
  filter_upwards [ht] with t ht m hmwin
  obtain ⟨u, hu⟩ := ht m hmwin
  change (Stationary.selectedZero (iteratedDeriv 1 (E.phase t m))).im = 0
  rw [hu.selected]
  rfl

theorem Discrete.stationaryPoint_real_eventually (E : Discrete) (C : Cesaro E.rate) :
    ∀ᶠ t in atTop, ∀ m : ℕ, (E.scales C).inWindow t m → (E.stationaryPoint t m).im = 0 := by
  obtain ⟨_, _, _, _, _, ht⟩ := E.proposition_2_4 C
  filter_upwards [ht] with t ht m hmwin
  obtain ⟨u, hu⟩ := ht m hmwin
  change (Stationary.selectedZero (iteratedDeriv 1 (E.phase t m))).im = 0
  rw [hu.selected]
  rfl

end CollisionTail
