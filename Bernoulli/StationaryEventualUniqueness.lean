module
public import Bernoulli.StationaryPaperSelection
public import Bernoulli.Proposition33

/-! Almost-sure eventual uniqueness for the meromorphic stationary equation
in Definition 1.18, including all times on a continuous-time path. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Filter MeasureTheory
open scoped Topology NNReal
namespace Stationary

theorem uniqueLeastZero_of_local_zero_iff (f g : ℂ → ℂ) (u : ℂ) (r : ℝ)
    (hu : IsLeastZero f u) (hf : ∀ v, IsLeastZero f v → v = u) (hur : ‖u‖ < r)
    (he : ∀ w, ‖w‖ < r → (f w = 0 ↔ g w = 0)) : ∃! v, IsLeastZero g v := by
  have hgu : g u = 0 := (he u hur).mp hu.1
  refine ⟨u, ⟨hgu, fun v hv => ?_⟩, fun v hv => ?_⟩
  · by_cases hnorm : ‖v‖ ≤ ‖u‖
    · exact hu.2 v ((he v (hnorm.trans_lt hur)).mpr hv)
    · exact (lt_of_not_ge hnorm).le
  · have hnorm : ‖v‖ ≤ ‖u‖ := hv.2 u hgu
    exact hf v ⟨(he v (hnorm.trans_lt hur)).mpr hv.1,
      fun w hw => hnorm.trans (hu.2 w hw)⟩

end Stationary
namespace CollisionTail

def Spatial.uniquePaperStationaryPoint (E : Spatial) (t : ℝ≥0) (m : ℕ) : Prop :=
  ∃! v, Stationary.IsLeastZero (LogPhase.stationaryEquation (-(t : ℝ))
    (fun k : Fin (m + 1) => E.rate k) (fun _ => -1)) v

def Discrete.uniquePaperStationaryPoint (E : Discrete) (t m : ℕ) : Prop :=
  ∃! v, Stationary.IsLeastZero (LogPhase.stationaryEquation 0
    (Sum.elim (fun k : Fin (m + 1) => E.rate k) (fun k : Fin t => E.temporalPole k))
    (Sum.elim (fun _ : Fin (m + 1) => -1) (fun k : Fin t => E.temporalWeight k))) v

theorem Spatial.uniquePaperStationaryPoint_eventually (E : Spatial) (C : Cesaro E.rate) :
    ∀ᶠ t in atTop, ∀ m, (E.scales C).inWindow t m → E.uniquePaperStationaryPoint t m := by
  obtain ⟨r, _, hr, hrad, _, ht⟩ := E.proposition_2_4 C
  change r < E.bounds.Rtwo at hrad
  filter_upwards [ht] with t ht m hm
  obtain ⟨u, hu⟩ := ht m hm
  apply Stationary.uniqueLeastZero_of_local_zero_iff _ _ (u : ℂ) E.bounds.Rminus hu.least hu.unique
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have hR : E.bounds.Rtwo < E.bounds.Rminus := half_lt_self E.bounds.Rminus_pos
    have hs : |u| ≤ r / 2 := hu.small
    linarith only [hs, hrad, hR, hr]
  · intro w hw
    exact LogPhase.stationaryEquation_zero_iff_small (-(t : ℝ))
      (fun k : Fin (m + 1) => E.rate k) (fun _ => -1) E.bounds.Rminus (fun k => E.pole_lower k) w hw

theorem Discrete.uniquePaperStationaryPoint_eventually (E : Discrete) (C : Cesaro E.rate) :
    ∀ᶠ t in atTop, ∀ m, (E.scales C).inWindow t m → E.uniquePaperStationaryPoint t m := by
  obtain ⟨r, _, hr, hrad, _, ht⟩ := E.proposition_2_4 C
  change r < E.bounds.Rtwo at hrad
  filter_upwards [ht] with t ht m hm
  obtain ⟨u, hu⟩ := ht m hm
  apply Stationary.uniqueLeastZero_of_local_zero_iff _ _ (u : ℂ) E.bounds.Rminus hu.least hu.unique
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have hR : E.bounds.Rtwo < E.bounds.Rminus := half_lt_self E.bounds.Rminus_pos
    have hs : |u| ≤ r / 2 := hu.small
    linarith only [hs, hrad, hR, hr]
  · intro w hw
    apply LogPhase.stationaryEquation_zero_iff_small 0
      (Sum.elim (fun k : Fin (m + 1) => E.rate k) (fun k : Fin t => E.temporalPole k))
      (Sum.elim (fun _ : Fin (m + 1) => -1) (fun k : Fin t => E.temporalWeight k)) E.bounds.Rminus _ w hw
    intro i
    cases i with
    | inl k => exact E.toSpatial.pole_lower k
    | inr k => exact E.temporalPole_lower k

theorem Spatial.theorem_1_20_ae {Ω : Type} [MeasurableSpace Ω] (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ≥0 → Ω → Fin N → ℕ)
    (P : ∀ i, HasEndpointLaws μ (fun t ω => X t ω i) (fun t => PureBirth.law E.toPureBirth t (x i)))
    (J : ∀ i, HasUnitBirthTransitions E μ (fun t ω => X t ω i))
    (hmono : ∀ i, ∀ᵐ ω ∂μ, Monotone (fun t => X t ω i)) :
    ∀ᵐ ω ∂μ, ∃ T₀ : ℝ≥0, ∀ t ≥ T₀, ∀ i, E.uniquePaperStationaryPoint t (X t ω i) := by
  have hloc := ae_all_iff.mpr (fun i => E.proposition_3_3_ae C (x i) μ
    (fun t ω => X t ω i) (P i) (J i) (hmono i))
  obtain ⟨T₁, h₁⟩ := eventually_atTop.mp (E.uniquePaperStationaryPoint_eventually C)
  filter_upwards [hloc] with ω hω
  choose T₀ h₀ using hω
  refine ⟨T₁ ⊔ Finset.univ.sup T₀, fun t ht i => h₁ t (le_sup_left.trans ht) _ ?_⟩
  exact h₀ i t ((Finset.le_sup (f := T₀) (Finset.mem_univ i)).trans (le_sup_right.trans ht))

theorem Discrete.theorem_1_20_ae {Ω : Type} [MeasurableSpace Ω] (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Fin N → ℕ)
    (P : ∀ i, HasEndpointLaws μ (fun t ω => X t ω i)
      (fun t => (Mixed.endpointLaw E.toMixed 0 t (x i)).toMeasure)) :
    ∀ᵐ ω ∂μ, ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ i, E.uniquePaperStationaryPoint t (X t ω i) := by
  have hloc := ae_all_iff.mpr (fun i => E.proposition_3_3_ae C (x i) μ
    (fun t ω => X t ω i) (P i))
  obtain ⟨T₁, h₁⟩ := eventually_atTop.mp (E.uniquePaperStationaryPoint_eventually C)
  filter_upwards [hloc] with ω hω
  choose T₀ h₀ using hω
  refine ⟨T₁ ⊔ Finset.univ.sup T₀, fun t ht i => h₁ t (le_sup_left.trans ht) _ ?_⟩
  exact h₀ i t ((Finset.le_sup (f := T₀) (Finset.mem_univ i)).trans (le_sup_right.trans ht))

end CollisionTail
