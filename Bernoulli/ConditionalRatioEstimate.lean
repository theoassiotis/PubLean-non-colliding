module
public import Mathlib.Tactic

/-! The quantitative ratio estimate used to condition on survival. -/
@[expose] public section
set_option autoImplicit false
namespace CollisionTail

theorem conditional_ratio_error (a b A c : ℝ) (hc : 0 < c) (hlow : c / 2 ≤ b) :
    |a / b - A / c| ≤ (2 / c) * |a - A| + (2 * |A| / c ^ 2) * |b - c| := by
  have hb : 0 < b := (half_pos hc).trans_le hlow
  have hinv : (1 : ℝ) / b ≤ 2 / c :=
    (div_le_div_iff₀ hb hc).mpr (by linarith)
  have hid : a / b - A / c = (a - A) / b + A * (c - b) / (b * c) := by
    field_simp
    ring
  rw [hid]
  calc
    _ ≤ |(a - A) / b| + |A * (c - b) / (b * c)| := abs_add_le _ _
    _ = (|a - A| + (|A| / c) * |b - c|) * (1 / b) := by
      simp only [abs_div, abs_mul, abs_of_pos hb, abs_of_pos hc]
      rw [abs_sub_comm c b]
      field_simp
    _ ≤ (|a - A| + (|A| / c) * |b - c|) * (2 / c) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

theorem conditional_ratio_error_rate (a b A c K₁ K₀ ε : ℝ) (hc : 0 < c) (hlow : c / 2 ≤ b)
    (h₁ : |a - A| ≤ K₁ * ε) (h₀ : |b - c| ≤ K₀ * ε) :
    |a / b - A / c| ≤ (2 * K₁ / c + 2 * |A| * K₀ / c ^ 2) * ε := by
  apply (conditional_ratio_error a b A c hc hlow).trans
  have hh := add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 / c))
    (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 2 * |A| / c ^ 2))
  convert! hh using 1
  ring

end CollisionTail
