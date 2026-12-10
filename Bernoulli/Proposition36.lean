module
public import Bernoulli.StationaryOrdering

/-! Proposition 3.6, equation (226), for both actual phase families.
The deterministic threshold works for all particle numbers and endpoints. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology NNReal
namespace CollisionTail

theorem Spatial.stationary_order_eventually (E : Spatial) (C : Cesaro E.rate) :
    ∀ᶠ t in atTop, ∀ m n, (E.scales C).inWindow t m → (E.scales C).inWindow t n →
      ((E.stationaryShift C t m).re < (E.stationaryShift C t n).re ↔ m < n) :=
  (E.phaseFamily C).stationary_order_eventually (E.proposition_2_3 C) (E.proposition_2_4 C)
    (E.mean_tendsto C) E.phaseJet_endpoint_strictMono

theorem Discrete.stationary_order_eventually (E : Discrete) (C : Cesaro E.rate) :
    ∀ᶠ t in atTop, ∀ m n, (E.scales C).inWindow t m → (E.scales C).inWindow t n →
      ((E.stationaryShift C t m).re < (E.stationaryShift C t n).re ↔ m < n) :=
  (E.phaseFamily C).stationary_order_eventually (E.proposition_2_3 C) (E.proposition_2_4 C)
    E.meanSum_tendsto E.phaseJet_endpoint_strictMono

theorem Spatial.proposition_3_6 (E : Spatial) (C : Cesaro E.rate) :
    ∃ T₀ : ℝ≥0, ∀ t > T₀, ∀ (N : ℕ) (y : Fin N → ℕ),
      (∀ i, (E.scales C).inWindow t (y i)) →
      (StrictMono (fun i => stationaryVector (E.scales C) E.phase t y i) ↔ StrictMono y) := by
  obtain ⟨T₀, ht⟩ := eventually_atTop.mp (E.stationary_order_eventually C)
  refine ⟨T₀, fun t hT N y hy => ?_⟩
  have hpair := ht t hT.le
  constructor <;> intro h i j hij
  · exact (hpair (y i) (y j) (hy i) (hy j)).mp (h hij)
  · exact (hpair (y i) (y j) (hy i) (hy j)).mpr (h hij)

theorem Discrete.proposition_3_6 (E : Discrete) (C : Cesaro E.rate) :
    ∃ T₀ : ℕ, ∀ t > T₀, ∀ (N : ℕ) (y : Fin N → ℕ),
      (∀ i, (E.scales C).inWindow t (y i)) →
      (StrictMono (fun i => stationaryVector (E.scales C) E.phase t y i) ↔ StrictMono y) := by
  obtain ⟨T₀, ht⟩ := eventually_atTop.mp (E.stationary_order_eventually C)
  refine ⟨T₀, fun t hT N y hy => ?_⟩
  have hpair := ht t hT.le
  constructor <;> intro h i j hij
  · exact (hpair (y i) (y j) (hy i) (hy j)).mp (h hij)
  · exact (hpair (y i) (y j) (hy i) (hy j)).mpr (h hij)

/-- The literal equality of events (226), for any realization. -/
theorem Spatial.proposition_3_6_events (E : Spatial) (C : Cesaro E.rate) {Ω : Type*}
    (N : ℕ) (X : ℝ≥0 → Ω → Fin N → ℕ) :
    ∃ T₀ : ℝ≥0, ∀ t > T₀,
      {ω | StrictMono (fun i => stationaryVector (E.scales C) E.phase t (X t ω) i) ∧
        ∀ i, (E.scales C).inWindow t (X t ω i)} =
      {ω | StrictMono (X t ω) ∧ ∀ i, (E.scales C).inWindow t (X t ω i)} := by
  obtain ⟨T₀, ht⟩ := E.proposition_3_6 C
  refine ⟨T₀, fun t hT => ?_⟩
  ext ω
  exact ⟨fun h => ⟨(ht t hT N (X t ω) h.2).mp h.1, h.2⟩,
    fun h => ⟨(ht t hT N (X t ω) h.2).mpr h.1, h.2⟩⟩

theorem Discrete.proposition_3_6_events (E : Discrete) (C : Cesaro E.rate) {Ω : Type*}
    (N : ℕ) (X : ℕ → Ω → Fin N → ℕ) :
    ∃ T₀ : ℕ, ∀ t > T₀,
      {ω | StrictMono (fun i => stationaryVector (E.scales C) E.phase t (X t ω) i) ∧
        ∀ i, (E.scales C).inWindow t (X t ω i)} =
      {ω | StrictMono (X t ω) ∧ ∀ i, (E.scales C).inWindow t (X t ω i)} := by
  obtain ⟨T₀, ht⟩ := E.proposition_3_6 C
  refine ⟨T₀, fun t hT => ?_⟩
  ext ω
  exact ⟨fun h => ⟨(ht t hT N (X t ω) h.2).mp h.1, h.2⟩,
    fun h => ⟨(ht t hT N (X t ω) h.2).mpr h.1, h.2⟩⟩

end CollisionTail
