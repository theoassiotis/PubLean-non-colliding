module

public import Bernoulli.FinitePaths
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Probability laws for finite weighted histories of a stochastic transition rule. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedPaths

open Bernoulli (History)

theorem weight_nonneg {S A : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (embed : A → S) {n : ℕ}
    (r : ℕ) (x : S) (p : History A n) : 0 ≤ weight W embed r x p := by
  induction n generalizing r x with
  | zero => exact zero_le_one
  | succ n ih =>
    obtain ⟨a, p⟩ := p
    exact mul_nonneg (hW r x (embed a)) (ih (r + 1) (embed a) p)

theorem term_nonneg {S A : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (initial : S → Prop) (safe : ℕ → S → S → Prop)
    (embed : A → S) {n : ℕ} (r : ℕ) (x y : S) (p : History A n) :
    0 ≤ term W initial safe embed r x y p := by
  unfold term
  split_ifs
  · exact weight_nonneg W hW embed r x p
  · exact le_refl 0

/-- The independent product weights on all finite histories have total mass one. -/
theorem weight_total {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z)
    (hrow : ∀ r x, ∑' z, ENNReal.ofReal (W r x z) = 1) (r n : ℕ) (x : S) :
    (∑' p : History S n, ENNReal.ofReal (weight W id r x p)) = 1 := by
  induction n generalizing r x with
  | zero => simp [weight]
  | succ n ih =>
    change (∑' p : S × History S n,
      ENNReal.ofReal (W r x p.1 * weight W id (r + 1) p.1 p.2)) = 1
    simp only [ENNReal.ofReal_mul (hW r x _)]
    rw [tsum_prod' (f := fun p : S × History S n =>
      ENNReal.ofReal (W r x p.1) * ENNReal.ofReal (weight W id (r + 1) p.1 p.2))]
    simp only [ENNReal.tsum_mul_left, ih, mul_one]
    exact hrow r x

/-- A genuine probability mass function on every finite history. -/
noncomputable def pathLaw {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z)
    (hrow : ∀ r x, ∑' z, ENNReal.ofReal (W r x z) = 1)
    (r n : ℕ) (x : S) : PMF (History S n) :=
  ⟨fun p => ENNReal.ofReal (weight W id r x p),
    CompleteLattice.summable.hasSum_iff.mpr (weight_total W hW hrow r n x)⟩

/-- Push the path law forward to the Boolean endpoint-and-survival event. -/
noncomputable def eventLaw {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z)
    (hrow : ∀ r x, ∑' z, ENNReal.ofReal (W r x z) = 1)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (r n : ℕ) (x y : S) : PMF Bool :=
  (pathLaw W hW hrow r n x).map
    (fun p => decide (endpoint id x p = y ∧ Survives initial safe id r x p))

/-- The true-event mass is exactly the sum of the independently defined killed terms. -/
theorem eventLaw_apply_true {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z)
    (hrow : ∀ r x, ∑' z, ENNReal.ofReal (W r x z) = 1)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (r n : ℕ) (x y : S) :
    eventLaw W hW hrow initial safe r n x y true =
      ∑' p : History S n, ENNReal.ofReal (term W initial safe id r x y p) := by
  rw [eventLaw, PMF.map_apply]
  apply tsum_congr
  intro p
  by_cases h : endpoint id x p = y ∧ Survives initial safe id r x p
  · simp [term, h, pathLaw]
    rfl
  · simp [term, h]

end WeightedPaths
