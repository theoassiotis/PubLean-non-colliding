module
public import Bernoulli.LocalizationEvents

/-! Proposition 3.2, (148)--(149), for the actual single-particle endpoint
laws in continuous time and with an arbitrary mixed discrete schedule. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory
open scoped Topology NNReal
namespace CollisionTail

def OneTimeTailLocalization {T : Type} [Preorder T] (S : ScaleData T)
    (law : T → ℕ → Measure ℕ) : Prop :=
  ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∃ TLD : T, ∀ x : ℕ, ∃ Mx : ℝ, 0 < Mx ∧
    ∀ t ≥ TLD,
      (law t x).real {m : ℕ | κ * S.gamma t * S.sigma t ^ 2 ≤ |(m : ℝ) - (S.centre t : ℝ)|} ≤
        Mx * Real.exp (-c * S.sigma t) ∧
      (law t x).real {m : ℕ | ¬S.inWindow t m} ≤ Mx * Real.exp (-c * S.sigma t)

theorem Spatial.proposition_3_2 (E : Spatial) (C : Cesaro E.rate) :
    OneTimeTailLocalization (E.scales C) (PureBirth.law E.toPureBirth) :=
  (E.localizationModel C).one_time_localization

theorem Discrete.proposition_3_2 (E : Discrete) (C : Cesaro E.rate) :
    OneTimeTailLocalization (E.scales C) (fun t x => (Mixed.endpointLaw E.toMixed 0 t x).toMeasure) :=
  (E.localizationModel C).one_time_localization

end CollisionTail
