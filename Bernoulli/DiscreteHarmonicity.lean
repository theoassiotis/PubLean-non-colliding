module

public import Bernoulli.OneStepHarmonicity
public import Bernoulli.HarmonicPathSum

/-! Exact finite-horizon harmonicity and a normalized Doob law on actual
mixed Bernoulli/geometric histories, retaining absolute starting times. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous
open scoped ENNReal

namespace CollisionTail

theorem Discrete.killedStep_h_nonneg (E : Discrete) {N : ℕ} (t : ℕ)
    (x y : Fin N → ℕ) : 0 ≤ Mixed.killedStep E.toMixed t x y * h E.rate y := by
  unfold Mixed.killedStep
  split_ifs with hs
  · exact mul_nonneg (Mixed.independentStep_nonneg E.toMixed t x y)
      (h_pos E.rate E.toSpatial.rate_pos y (Mixed.survivesStep_strictMono E.toMixed t x y hs).2).le
  · simp

theorem Discrete.harmonic_row_ennreal (E : Discrete) {N : ℕ} (t : ℕ)
    (x : Fin N → ℕ) :
    (∑' y, if Mixed.SurvivesStep E.toMixed t x y then
      ENNReal.ofReal (Mixed.independentStep E.toMixed t x y) *
        ENNReal.ofReal (h E.rate y) else 0) =
      if StrictMono x then ENNReal.ofReal (h E.rate x) else 0 := by
  by_cases hx : StrictMono x
  · rw [ite_eq_left hx]
    have hs := E.killedStep_h_hasSum t x hx
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (E.killedStep_h_nonneg t x) hs.summable]
    apply tsum_congr
    intro y
    by_cases hy : Mixed.SurvivesStep E.toMixed t x y
    · simp only [hy, ite_true, Mixed.killedStep,
        ENNReal.ofReal_mul (Mixed.independentStep_nonneg E.toMixed t x y)]
    · simp [hy, Mixed.killedStep]
  · have hs (y) : ¬ Mixed.SurvivesStep E.toMixed t x y := fun h => hx h.1
    simp [hx, hs]

theorem Discrete.harmonic_path_total (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) :
    (∑' p : Bernoulli.History (Fin N → ℕ) n,
      WeightedPaths.harmonicWeight (Mixed.independentStep E.toMixed) StrictMono
        (Mixed.SurvivesStep E.toMixed) (fun y => ENNReal.ofReal (h E.rate y)) r x p) =
      ENNReal.ofReal (h E.rate x) := by
  simpa only [hx, ite_true] using WeightedPaths.harmonicWeight_total
    (Mixed.independentStep E.toMixed) (Mixed.independentStep_nonneg E.toMixed)
    StrictMono (Mixed.SurvivesStep E.toMixed) (fun y => ENNReal.ofReal (h E.rate y))
    (fun t z y h => (Mixed.survivesStep_strictMono E.toMixed t z y h).2)
    (fun t z => by
      by_cases hz : StrictMono z <;>
        simpa only [hz, ite_true, ite_false] using! E.harmonic_row_ennreal (N := N) t z) r n x

theorem Discrete.killed_h_total_ennreal (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) :
    (∑' y, ENNReal.ofReal (Mixed.killed E.toMixed r n x y) * ENNReal.ofReal (h E.rate y)) =
      ENNReal.ofReal (h E.rate x) := by
  have hs := WeightedPaths.harmonic_endpoint_total
    (Mixed.independentStep E.toMixed) (Mixed.independentStep_nonneg E.toMixed)
    StrictMono (Mixed.SurvivesStep E.toMixed) (fun y => ENNReal.ofReal (h E.rate y))
    (fun t z y h => (Mixed.survivesStep_strictMono E.toMixed t z y h).2)
    (fun t z => by
      by_cases hz : StrictMono z <;>
        simpa only [hz, ite_true, ite_false] using! E.harmonic_row_ennreal (N := N) t z) r n x
  have he (y : Fin N → ℕ) :
      (∑' p : Bernoulli.History (Fin N → ℕ) n,
        ENNReal.ofReal (WeightedPaths.term (Mixed.independentStep E.toMixed) StrictMono
          (Mixed.SurvivesStep E.toMixed) id r x y p)) =
        ENNReal.ofReal (Mixed.killed E.toMixed r n x y) := by
    rw [← Mixed.killedEventLaw_true]
    exact (WeightedPaths.eventLaw_apply_true (Mixed.independentStep E.toMixed)
      (Mixed.independentStep_nonneg E.toMixed) (Mixed.independentStep_total E.toMixed)
      StrictMono (Mixed.SurvivesStep E.toMixed) r n x y).symm
  simpa only [he, hx, ite_true] using hs

theorem Discrete.killed_h_nonneg (E : Discrete) {N : ℕ} (r n : ℕ)
    (x y : Fin N → ℕ) : 0 ≤ Mixed.killed E.toMixed r n x y * h E.rate y := by
  by_cases hy : StrictMono y
  · exact mul_nonneg (Mixed.killed_nonneg E.toMixed r n x y)
      (h_pos E.rate E.toSpatial.rate_pos y hy).le
  · rw [Mixed.killed_zero_outside_chamber E.toMixed r n x y hy, zero_mul]

/-- Harmonicity for the actual independently killed kernel over any finite
horizon, including zero. No harmonicity assumption or determinant definition
of the killed kernel is used. -/
theorem Discrete.killed_h_hasSum (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) :
    HasSum (fun y => Mixed.killed E.toMixed r n x y * h E.rate y) (h E.rate x) := by
  have he := E.killed_h_total_ennreal r n x hx
  have hs := WeightedPaths.hasSum_toReal_of_sum_eq _ _ he ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Mixed.killed_nonneg E.toMixed r n x _),
    ← ENNReal.ofReal_mul (Mixed.killed_nonneg E.toMixed r n x _),
    ENNReal.toReal_ofReal (E.killed_h_nonneg r n x _),
    ENNReal.toReal_ofReal (h_pos E.rate E.toSpatial.rate_pos x hx).le] using hs

/-- A genuine probability mass function on the finite independent histories,
weighted by survival and the terminal h_N ratio. -/
noncomputable def Discrete.doobPathLaw (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) : PMF (Bernoulli.History (Fin N → ℕ) n) :=
  ⟨fun p => WeightedPaths.harmonicWeight (Mixed.independentStep E.toMixed) StrictMono
      (Mixed.SurvivesStep E.toMixed) (fun y => ENNReal.ofReal (h E.rate y)) r x p /
        ENNReal.ofReal (h E.rate x), by
    apply CompleteLattice.summable.hasSum_iff.mpr
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, E.harmonic_path_total r n x hx, ← div_eq_mul_inv]
    exact ENNReal.div_self (ENNReal.ofReal_ne_zero_iff.mpr
      (h_pos E.rate E.toSpatial.rate_pos x hx)) ENNReal.ofReal_ne_top⟩

theorem Discrete.doobPathLaw_apply (E : Discrete) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) (p : Bernoulli.History (Fin N → ℕ) n) :
    E.doobPathLaw r n x hx p =
      if WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id r x p then
        ENNReal.ofReal (WeightedPaths.weight (Mixed.independentStep E.toMixed) id r x p) *
          ENNReal.ofReal (h E.rate (WeightedPaths.endpoint id x p)) / ENNReal.ofReal (h E.rate x)
        else 0 := by
  change WeightedPaths.harmonicWeight (Mixed.independentStep E.toMixed) StrictMono
    (Mixed.SurvivesStep E.toMixed) (fun y => ENNReal.ofReal (h E.rate y)) r x p /
      ENNReal.ofReal (h E.rate x) = _
  rw [WeightedPaths.harmonicWeight]
  split_ifs <;> simp

end CollisionTail
