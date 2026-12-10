module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-! Bounds for differences of inclusive spatial prefix sums. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PrefixBounds

noncomputable def sum (f : ℕ → ℝ) (m : ℕ) : ℝ := ∑ k ∈ Finset.range (m + 1), f k

theorem difference_of_le (f : ℕ → ℝ) (lo hi : ℝ)
    (hf : ∀ k, lo ≤ f k ∧ f k ≤ hi) (m z : ℕ) (hzm : z ≤ m) :
    lo * ((m : ℝ) - z) ≤ sum f m - sum f z ∧
      sum f m - sum f z ≤ hi * ((m : ℝ) - z) := by
  have heq : m + 1 = (z + 1) + (m - z) := by omega
  have hsum : sum f m - sum f z = ∑ k ∈ Finset.range (m - z), f (z + 1 + k) := by
    unfold sum
    rw [heq, Finset.sum_range_add]
    ring
  have hc : ((m - z : ℕ) : ℝ) = (m : ℝ) - z := Nat.cast_sub hzm
  rw [hsum]
  constructor
  · calc
      _ = ∑ _k ∈ Finset.range (m - z), lo := by simp [hc]; ring
      _ ≤ _ := Finset.sum_le_sum (fun k _ => (hf _).1)
  · calc
      _ ≤ ∑ _k ∈ Finset.range (m - z), hi := Finset.sum_le_sum (fun k _ => (hf _).2)
      _ = _ := by simp [hc]; ring

theorem difference (f : ℕ → ℝ) (lo hi : ℝ) (hf : ∀ k, lo ≤ f k ∧ f k ≤ hi) (m z : ℕ) :
    (if z ≤ m then lo else hi) * ((m : ℝ) - z) ≤ sum f m - sum f z ∧
      sum f m - sum f z ≤ (if z ≤ m then hi else lo) * ((m : ℝ) - z) := by
  by_cases hzm : z ≤ m
  · simpa only [ite_true, hzm] using difference_of_le f lo hi hf m z hzm
  · have h := difference_of_le f lo hi hf z m (by omega)
    simp only [ite_eq_right hzm]
    constructor <;> nlinarith [h.1, h.2]

theorem abs_difference (f : ℕ → ℝ) (hi : ℝ) (hf : ∀ k, 0 ≤ f k ∧ f k ≤ hi) (m z : ℕ) :
    |sum f m - sum f z| ≤ hi * |(m : ℝ) - z| := by
  by_cases hzm : z ≤ m
  · have h := difference_of_le f 0 hi hf m z hzm
    have hcast : (z : ℝ) ≤ m := by exact_mod_cast hzm
    rw [abs_of_nonneg (by linarith [h.1]), abs_of_nonneg (sub_nonneg.mpr hcast)]
    exact h.2
  · have h := difference_of_le f 0 hi hf z m (by omega)
    have hcast : (m : ℝ) ≤ z := by exact_mod_cast (show m ≤ z by omega)
    rw [abs_of_nonpos (by linarith [h.1]), abs_of_nonpos (sub_nonpos.mpr hcast)]
    nlinarith [h.2]

end PrefixBounds
