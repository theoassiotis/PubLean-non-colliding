module

public import Bernoulli.HistoryConcatenation

/-! The Markov survival formula as an identity of actual history sums. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Bernoulli (History)
open scoped ENNReal

namespace WeightedPaths

noncomputable def survivalMass {S : Type} (W : ℕ → S → S → ℝ)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (r n : ℕ) (x : S) : ℝ≥0∞ :=
  ∑' p : History S n, harmonicWeight W initial safe (fun _ => 1) r x p

theorem harmonicWeight_eq_survival_mul {S : Type} (W : ℕ → S → S → ℝ)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (H : S → ℝ≥0∞)
    {n : ℕ} (r : ℕ) (x : S) (p : History S n) :
    harmonicWeight W initial safe H r x p =
      harmonicWeight W initial safe (fun _ => 1) r x p * H (endpoint id x p) := by
  unfold harmonicWeight
  split_ifs <;> simp

theorem survivalMass_ne_zero_of_harmonic_total {S : Type} (W : ℕ → S → S → ℝ)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (H : S → ℝ≥0∞)
    (r n : ℕ) (x : S) (hH : H x ≠ 0)
    (htotal : (∑' p : History S n, harmonicWeight W initial safe H r x p) = H x) :
    survivalMass W initial safe r n x ≠ 0 := by
  intro hz
  have hp : ∀ p : History S n, harmonicWeight W initial safe (fun _ => 1) r x p = 0 :=
    tsum_eq_zero_iff.mp hz
  apply hH
  rw [← htotal]
  apply tsum_eq_zero_iff.mpr
  intro p
  rw [harmonicWeight_eq_survival_mul, hp p, zero_mul]

theorem survivalWeight_sum_append {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (initial : S → Prop)
    (safe : ℕ → S → S → Prop) (hsafe : ∀ r x z, safe r x z → initial x)
    {n m : ℕ} (r : ℕ) (x : S) (p : History S n) :
    (∑' q : History S m, harmonicWeight W initial safe (fun _ => 1) r x (append p q)) =
      if Survives initial safe id r x p then ENNReal.ofReal (weight W id r x p) *
        survivalMass W initial safe (r + n) m (endpoint id x p) else 0 := by
  simp_rw [harmonicWeight_append W hW initial safe hsafe]
  by_cases hp : Survives initial safe id r x p
  · simp only [hp, ite_true, ENNReal.tsum_mul_left, survivalMass]
  · simp [hp]

end WeightedPaths
