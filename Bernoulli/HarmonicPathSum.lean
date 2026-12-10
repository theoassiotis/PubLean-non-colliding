module

public import Bernoulli.PathProbability

/-! Iterating a nonnegative harmonic function through independently killed
histories. All rearrangements take place in ENNReal and require no hidden
integrability assumption. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
open Bernoulli (History)
open scoped ENNReal

namespace WeightedPaths

noncomputable def harmonicWeight {S : Type} (W : ℕ → S → S → ℝ)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (H : S → ℝ≥0∞)
    {n : ℕ} (r : ℕ) (x : S) (p : History S n) : ℝ≥0∞ :=
  if Survives initial safe id r x p then
    ENNReal.ofReal (weight W id r x p) * H (endpoint id x p) else 0

theorem harmonicWeight_succ {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (initial : S → Prop)
    (safe : ℕ → S → S → Prop) (H : S → ℝ≥0∞) (r n : ℕ)
    (x z : S) (p : History S n) :
    harmonicWeight W initial safe H (n := n + 1) r x (z, p) =
      if safe r x z then ENNReal.ofReal (W r x z) *
        harmonicWeight W initial safe H (r + 1) z p else 0 := by
  by_cases hs : safe r x z
  · by_cases hp : Survives initial safe id (r + 1) z p
    · simp [harmonicWeight, Survives, weight, endpoint, hs, hp,
        ENNReal.ofReal_mul (hW r x z), mul_assoc]
    · simp [harmonicWeight, Survives, hs, hp]
  · simp [harmonicWeight, Survives, hs]

theorem harmonicWeight_total {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (initial : S → Prop)
    (safe : ℕ → S → S → Prop) (H : S → ℝ≥0∞)
    (hsafe : ∀ r x z, safe r x z → initial z)
    (hrow : ∀ r x, (∑' z, if safe r x z then
        ENNReal.ofReal (W r x z) * H z else 0) =
      if initial x then H x else 0) (r n : ℕ) (x : S) :
    (∑' p : History S n, harmonicWeight W initial safe H r x p) =
      if initial x then H x else 0 := by
  induction n generalizing r x with
  | zero => simp [harmonicWeight, Survives, weight, endpoint]
  | succ n ih =>
    change (∑' p : S × History S n, harmonicWeight W initial safe H (n := n + 1) r x p) = _
    rw [tsum_prod']
    simp_rw [harmonicWeight_succ W hW]
    have he (z : S) : (∑' p : History S n, if safe r x z then
        ENNReal.ofReal (W r x z) * harmonicWeight W initial safe H (r + 1) z p else 0) =
        if safe r x z then ENNReal.ofReal (W r x z) * H z else 0 := by
      by_cases hs : safe r x z
      · simp only [hs, ite_true, ENNReal.tsum_mul_left, ih, hsafe r x z hs]
      · simp [hs]
    simp_rw [he]
    exact hrow r x

/-- Summing by endpoints gives the same harmonic mass as summing histories. -/
theorem harmonic_endpoint_total {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (initial : S → Prop)
    (safe : ℕ → S → S → Prop) (H : S → ℝ≥0∞)
    (hsafe : ∀ r x z, safe r x z → initial z)
    (hrow : ∀ r x, (∑' z, if safe r x z then
        ENNReal.ofReal (W r x z) * H z else 0) =
      if initial x then H x else 0) (r n : ℕ) (x : S) :
    (∑' y, (∑' p : History S n, ENNReal.ofReal (term W initial safe id r x y p)) * H y) =
      if initial x then H x else 0 := by
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  have he (p : History S n) :
      (∑' y, ENNReal.ofReal (term W initial safe id r x y p) * H y) =
        harmonicWeight W initial safe H r x p := by
    by_cases hs : Survives initial safe id r x p
    · simp only [term, hs, and_true, harmonicWeight, ite_true]
      simp only [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, ite_mul, zero_mul]
      rw [tsum_eq_single (endpoint id x p)]
      · simp
      · intro y hy
        simp [Ne.symm hy]
    · simp [term, hs, harmonicWeight]
  simp_rw [he]
  exact harmonicWeight_total W hW initial safe H hsafe hrow r n x

end WeightedPaths
