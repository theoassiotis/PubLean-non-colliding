module

public import Bernoulli.ScanHarmonicity
public import Bernoulli.DiscreteHarmonicity

/-! Harmonicity for the actual independently killed continuous-time kernel,
proved by Poissonizing the sequential scan histories. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous MeasureTheory
open scoped ENNReal NNReal

namespace CollisionTail

theorem Spatial.killed_h_total_ennreal (E : Spatial) {N : ℕ} (t : ℝ≥0)
    (x : Fin N → ℕ) (hx : StrictMono x) :
    (∑' y, ENNReal.ofReal (PureBirth.killed E.toPureBirth t x y) * ENNReal.ofReal (h E.rate y)) =
      ENNReal.ofReal (h E.rate x) := by
  have hk (y : Fin N → ℕ) : ENNReal.ofReal (PureBirth.killed E.toPureBirth t x y) =
      ∑' n, ENNReal.ofReal (PureBirth.poissonWeight (PureBirth.jointClock E.toPureBirth N * t) n) *
        (∑' p : Bernoulli.History (Fin N → ℕ) n,
          ENNReal.ofReal (WeightedPaths.term (fun _ => PureBirth.scanStep E.toPureBirth) StrictMono
            (fun _ z y => StrictMono z ∧ StrictMono y) id 0 x y p)) := by
    rw [PureBirth.killed, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      PureBirth.killedLaw, Measure.sum_apply _ (measurableSet_singleton true)]
    apply tsum_congr
    intro n
    rw [smul_apply, smul_eq_mul, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
    congr 1
    exact WeightedPaths.eventLaw_apply_true (fun _ => PureBirth.scanStep E.toPureBirth)
      (fun _ => PureBirth.scanStep_nonneg E.toPureBirth) (fun _ => PureBirth.scanStep_total_ennreal E.toPureBirth)
      StrictMono (fun _ z y => StrictMono z ∧ StrictMono y) 0 n x y
  simp_rw [hk, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  have hi (n : ℕ) :
      (∑' y, (ENNReal.ofReal (PureBirth.poissonWeight (PureBirth.jointClock E.toPureBirth N * t) n) *
        ∑' p : Bernoulli.History (Fin N → ℕ) n,
          ENNReal.ofReal (WeightedPaths.term (fun _ => PureBirth.scanStep E.toPureBirth) StrictMono
            (fun _ z y => StrictMono z ∧ StrictMono y) id 0 x y p)) * ENNReal.ofReal (h E.rate y)) =
      ENNReal.ofReal (PureBirth.poissonWeight (PureBirth.jointClock E.toPureBirth N * t) n) *
        ENNReal.ofReal (h E.rate x) := by
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left]
    congr 1
    exact scan_harmonic_endpoint_total E.toPureBirth 0 n x hx
  simp_rw [hi]
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (PureBirth.poissonWeight_nonneg _)
    (PureBirth.poissonWeight_hasSum _).summable, (PureBirth.poissonWeight_hasSum _).tsum_eq,
    ENNReal.ofReal_one, one_mul]

theorem Spatial.killed_h_nonneg (E : Spatial) {N : ℕ} (t : ℝ≥0)
    (x y : Fin N → ℕ) : 0 ≤ PureBirth.killed E.toPureBirth t x y * h E.rate y := by
  by_cases hy : StrictMono y
  · exact mul_nonneg measureReal_nonneg (h_pos E.rate E.rate_pos y hy).le
  · rw [PureBirth.killed_zero_outside_chamber E.toPureBirth t x y hy, zero_mul]

/-- The continuous-time expectation equality preceding (259), for the actual
Poissonized independent paths killed on their first collision. -/
theorem Spatial.killed_h_hasSum (E : Spatial) {N : ℕ} (t : ℝ≥0)
    (x : Fin N → ℕ) (hx : StrictMono x) :
    HasSum (fun y => PureBirth.killed E.toPureBirth t x y * h E.rate y) (h E.rate x) := by
  have he := E.killed_h_total_ennreal t x hx
  have hs := WeightedPaths.hasSum_toReal_of_sum_eq _ _ he ENNReal.ofReal_ne_top
  have hn (y) : 0 ≤ PureBirth.killed E.toPureBirth t x y := measureReal_nonneg
  simpa only [← ENNReal.ofReal_mul (hn _), ENNReal.toReal_ofReal (E.killed_h_nonneg t x _),
    ENNReal.toReal_ofReal (h_pos E.rate E.rate_pos x hx).le] using hs

end CollisionTail
