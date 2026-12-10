module
public import Bernoulli.ComplementDecay
public import Bernoulli.LocalContourMoments

/-! Exact central/complementary splitting, with a uniform length estimate. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set MeasureTheory
namespace Saddle

noncomputable def complementaryIntegral (B C : ℝ → ℂ) (φ θ δ : ℝ) : ℂ :=
  (∫ x in -φ..-δ, B x) + (∫ x in δ..φ, B x) + (∫ a in θ - 2 * Real.pi..-θ, C a)

theorem split_integral (B C : ℝ → ℂ) (φ θ δ : ℝ) (hδ : 0 ≤ δ) (hδφ : δ ≤ φ)
    (hB : IntervalIntegrable B volume (-φ) φ) :
    (∫ x in -φ..φ, B x) + (∫ a in θ - 2 * Real.pi..-θ, C a) =
      (∫ x in -δ..δ, B x) + complementaryIntegral B C φ θ δ := by
  have h₁ : IntervalIntegrable B volume (-φ) (-δ) :=
    hB.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
  have h₂ : IntervalIntegrable B volume (-δ) δ :=
    hB.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have h₃ : IntervalIntegrable B volume δ φ :=
    hB.mono_set (by rw [uIcc_of_le hδφ, uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
  have hh := intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂] at hh
  dsimp [complementaryIntegral]
  linear_combination -hh

theorem complementaryIntegral_bound (B C : ℝ → ℂ) (φ θ δ A R H : ℝ)
    (hδ : 0 ≤ δ) (hδφ : δ ≤ φ) (hθ : 0 ≤ θ) (hπ : θ ≤ Real.pi)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hB : ∀ x ∈ Icc (-φ) (-δ) ∪ Icc δ φ, ‖B x‖ ≤ A * H)
    (hC : ∀ a ∈ Icc (θ - 2 * Real.pi) (-θ), ‖C a‖ ≤ R * H) :
    ‖complementaryIntegral B C φ θ δ‖ ≤ (2 * A * φ + 2 * Real.pi * R) * H := by
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := B) (a := -φ) (b := -δ) (C := A * H) (by
      rw [uIoc_of_le (by linarith)]
      intro x hx; exact hB x (Or.inl ⟨hx.1.le, hx.2⟩))
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := B) (a := δ) (b := φ) (C := A * H) (by
      rw [uIoc_of_le hδφ]
      intro x hx; exact hB x (Or.inr ⟨hx.1.le, hx.2⟩))
  have h₃ := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := C) (a := θ - 2 * Real.pi) (b := -θ) (C := R * H) (by
      rw [uIoc_of_le (by linarith)]
      intro x hx; exact hC x ⟨hx.1.le, hx.2⟩)
  rw [abs_of_nonneg (by linarith)] at h₁ h₂ h₃
  have hh := (norm_add_le ((∫ x in -φ..-δ, B x) + (∫ x in δ..φ, B x))
    (∫ a in θ - 2 * Real.pi..-θ, C a)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  exact hh.trans (by
    nlinarith [mul_nonneg (mul_nonneg hA hH) hδ,
      mul_nonneg (mul_nonneg hR hH) hθ])

end Saddle
