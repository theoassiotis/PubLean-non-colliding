module

public import Bernoulli.DiscreteDoobLaw
public import Bernoulli.HistoryConcatenation

/-! Consistency of the normalized finite-time discrete Doob laws. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous
open scoped ENNReal

namespace CollisionTail

theorem Discrete.doobPathLaw_consistent (E : Discrete) {N : ℕ} (r n m : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) :
    (E.doobPathLaw r (m + n) x hx).map (WeightedPaths.prefixHistory n m) =
      E.doobPathLaw r n x hx := by
  apply PMF.ext
  intro p
  rw [PMF.map_apply]
  rw [WeightedPaths.sum_prefix_fiber]
  change (∑' q : Bernoulli.History (Fin N → ℕ) m,
      WeightedPaths.harmonicWeight (Mixed.independentStep E.toMixed) StrictMono
        (Mixed.SurvivesStep E.toMixed) (fun y => ENNReal.ofReal (h E.rate y)) r x
          (WeightedPaths.append p q) / ENNReal.ofReal (h E.rate x)) =
    WeightedPaths.harmonicWeight (Mixed.independentStep E.toMixed) StrictMono
      (Mixed.SurvivesStep E.toMixed) (fun y => ENNReal.ofReal (h E.rate y)) r x p /
        ENNReal.ofReal (h E.rate x)
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  congr 1
  apply WeightedPaths.harmonicWeight_sum_append
    (Mixed.independentStep E.toMixed) (Mixed.independentStep_nonneg E.toMixed)
    StrictMono (Mixed.SurvivesStep E.toMixed) (fun _ _ _ h => h.1)
    (fun t z y h => (Mixed.survivesStep_strictMono E.toMixed t z y h).2)
  intro t z
  by_cases hz : StrictMono z <;>
    simpa only [hz, ite_true, ite_false] using! E.harmonic_row_ennreal (N := N) t z

end CollisionTail
