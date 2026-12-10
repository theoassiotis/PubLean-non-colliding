module

public import Bernoulli.DescentCircleRegimes
public import Bernoulli.StationaryRegimes
public import Bernoulli.CompactDescent

/-! The descent circles are admissible around the actual selected stationary
point, uniformly on the endpoint window at sufficiently large times. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Filter
open scoped Topology NNReal

namespace CollisionTail

theorem Spatial.stationary_circle_eventually (E : Spatial) (C : Cesaro E.rate) :
    ∀ᶠ t in atTop, ∀ m : ℕ, (E.scales C).inWindow t m →
      E.stationaryPoint t m = ((E.stationaryPoint t m).re : ℂ) ∧
      CircleDescentProperties (E.phase t m) E.descentDomain
        (E.stationaryPoint t m).re E.bounds.Rcircle := by
  have hsmall := (E.proposition_2_4 C).selected_small_eventually (E.mean_tendsto C)
    E.bounds.shiftRadius E.bounds.shiftRadius_pos
  filter_upwards [hsmall, E.stationaryPoint_real_eventually C] with t ht hreal m hmwin
  have hn : ‖E.stationaryPoint t m‖ < E.bounds.shiftRadius := ht m hmwin
  have hu := (Complex.abs_re_le_norm (E.stationaryPoint t m)).trans_lt hn
  refine ⟨?_, E.proposition_2_7 t m _ hu⟩
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using hreal m hmwin

theorem Discrete.stationary_circle_eventually (E : Discrete) (C : Cesaro E.rate) :
    ∀ᶠ t in atTop, ∀ m : ℕ, (E.scales C).inWindow t m →
      E.stationaryPoint t m = ((E.stationaryPoint t m).re : ℂ) ∧
      CircleDescentProperties (E.phase t m) E.descentDomain
        (E.stationaryPoint t m).re E.bounds.Rcircle := by
  have hsmall := (E.proposition_2_4 C).selected_small_eventually E.meanSum_tendsto
    E.bounds.shiftRadius E.bounds.shiftRadius_pos
  filter_upwards [hsmall, E.stationaryPoint_real_eventually C] with t ht hreal m hmwin
  have hn : ‖E.stationaryPoint t m‖ < E.bounds.shiftRadius := ht m hmwin
  have hu := (Complex.abs_re_le_norm (E.stationaryPoint t m)).trans_lt hn
  refine ⟨?_, E.proposition_2_7 t m _ hu⟩
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using hreal m hmwin

end CollisionTail
