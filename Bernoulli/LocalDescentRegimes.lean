module

public import Bernoulli.LocalDescentProperties
public import Bernoulli.StationaryRegimes

/-! Proposition 2.8 for the actual phases in both time regimes. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Filter
open scoped Topology NNReal

namespace CollisionTail

/-- Proposition 2.8, continuous time: one radius and one time threshold work
for every endpoint in the full finite-time window. -/
theorem Spatial.proposition_2_8 (E : Spatial) (C : Cesaro E.rate) :
    LocalDescentProperties (E.scales C) E.phase := by
  apply (E.phaseFamily C).proposition_2_8 (E.mean_tendsto C) 1 (by norm_num)
  · intro t
    simp only [one_mul, Spatial.scales, le_refl]
  · intro t m n x
    exact LogPhase.jet_im_ofReal (-(t : ℝ)) (fun k : Fin (m + 1) => E.rate k)
      (fun _ => -1) n x

/-- Proposition 2.8, arbitrary mixed Bernoulli/geometric schedules, retaining
absolute time indices in the phase. -/
theorem Discrete.proposition_2_8 (E : Discrete) (C : Cesaro E.rate) :
    LocalDescentProperties (E.scales C) E.phase := by
  apply (E.phaseFamily C).proposition_2_8 E.meanSum_tendsto
    (min E.bounds.L E.bounds.U⁻¹) (lt_min E.bounds.L_pos (inv_pos.mpr E.bounds.U_pos))
  · intro t
    simpa only [Discrete.scales, mul_comm] using E.meanSum_lower t
  · intro t m n x
    exact LogPhase.jet_im_ofReal 0
      (Sum.elim (fun k : Fin (m + 1) => E.rate k) (fun k : Fin t => E.temporalPole k))
      (Sum.elim (fun _ : Fin (m + 1) => -1) (fun k : Fin t => E.temporalWeight k)) n x

/-- The explicit threshold form of the source statement. -/
theorem LocalDescentProperties.threshold {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ} (P : LocalDescentProperties S phase) :
    ∃ M₁ M₂ ε : ℝ, 0 < M₁ ∧ 1 ≤ M₂ ∧ 0 < ε ∧ ∃ TSD : T,
      ∀ t ≥ TSD, ∀ m : ℕ, S.inWindow t m →
        LocalCurveCertificate (phase t m)
          (Stationary.selectedZero (iteratedDeriv 1 (phase t m))) M₁ M₂ ε := by
  obtain ⟨M₁, M₂, ε, hM₁, hM₂, hε, ht⟩ := P
  obtain ⟨TSD, hT⟩ := eventually_atTop.mp ht
  exact ⟨M₁, M₂, ε, hM₁, hM₂, hε, TSD, fun t ht m hm => (hT t ht m hm).1⟩

end CollisionTail
