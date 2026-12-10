module
public import Bernoulli.SpliceSegments
public import Bernoulli.SpliceInjective

/-! The positively oriented closed contour has exactly the trace of the source's
piecewise parametrization with its compact endpoint convention. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Set
namespace Splice

theorem image_descending {E : Type} (p : ℝ → E) (a b : ℝ) (h : b < a) :
    (fun t => p ((b - a) * t + a)) '' Icc (0 : ℝ) 1 = p '' Icc b a := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(b - a) * t + a, ?_, rfl⟩
    constructor <;> nlinarith [ht.1, ht.2]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(a - x) / (a - b), ?_, ?_⟩
    · constructor
      · exact div_nonneg (by linarith [hx.2]) (sub_pos.mpr h).le
      · exact (div_le_one (sub_pos.mpr h)).mpr (by linarith [hx.1])
    · apply congrArg p
      have hn : a - b ≠ 0 := (sub_pos.mpr h).ne'
      field_simp
      ring

theorem closedCurve_trace (f : ℂ → ℂ) (u R θ : ℝ) (hR : 0 < R)
    (hθ : 0 < θ) (hπ : θ < Real.pi) :
    (closedCurve f u R θ (phi_pos hR hθ hπ).ne').trace =
      LocalDescent.curve f u '' Icc (-phi R θ) (phi R θ) ∪
      Descent.circle (center f u R θ) R '' Icc (θ - 2 * Real.pi) (-θ) := by
  have hp := phi_pos hR hθ hπ
  have hb := image_descending (LocalDescent.curve f u) (phi R θ) (-phi R θ) (by linarith)
  have hr := image_descending (Descent.circle (center f u R θ) R) (-θ) (θ - 2 * Real.pi) (by linarith)
  have ha : -phi R θ - phi R θ = -2 * phi R θ := by ring
  have hc : θ - 2 * Real.pi - -θ = 2 * θ - 2 * Real.pi := by ring
  simp only [ha, hc, ← sub_eq_add_neg] at hb hr
  change (⋃ i : Fin 2, (![blueSegment f u R θ, longSegment (center f u R θ) R θ] i) '' Icc (0 : ℝ) 1) = _
  have hi : (⋃ i : Fin 2, (![blueSegment f u R θ, longSegment (center f u R θ) R θ] i) '' Icc (0 : ℝ) 1) =
      blueSegment f u R θ '' Icc (0 : ℝ) 1 ∪ longSegment (center f u R θ) R θ '' Icc (0 : ℝ) 1 := by
    ext z
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hi | hi)
      · exact ⟨0, hi⟩
      · exact ⟨1, hi⟩
  rw [hi]
  exact congrArg₂ (· ∪ ·) hb hr

theorem circle_period (c R a : ℝ) : Descent.circle c R (a + 2 * Real.pi) = Descent.circle c R a := by
  simp [Descent.circle]

theorem long_trace (c R θ : ℝ) (_hθ : 0 < θ) (hπ : θ < Real.pi) :
    Descent.circle c R '' Icc (θ - 2 * Real.pi) (-θ) =
      Descent.circle c R '' (Icc (-Real.pi) (-θ) ∪ Icc θ Real.pi) := by
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    by_cases h : -Real.pi ≤ a
    · exact ⟨a, Or.inl ⟨h, ha.2⟩, rfl⟩
    · refine ⟨a + 2 * Real.pi, Or.inr ⟨by linarith [ha.1], by linarith⟩, ?_⟩
      exact circle_period c R a
  · rintro ⟨a, ha, rfl⟩
    rcases ha with ha | ha
    · exact ⟨a, ⟨by linarith [ha.1], ha.2⟩, rfl⟩
    · refine ⟨a - 2 * Real.pi, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_⟩
      have hh := circle_period c R (a - 2 * Real.pi)
      simpa only [sub_add_cancel] using hh.symm

theorem trace_eq_source (f : ℂ → ℂ) (u R θ : ℝ) (hR : 0 < R)
    (hθ : 0 < θ) (hπ : θ < Real.pi) :
    (closedCurve f u R θ (phi_pos hR hθ hπ).ne').trace =
      curve f u R θ '' Icc (-extent R θ) (extent R θ) := by
  have hp := phi_pos hR hθ hπ
  have hs := speed_pos hR hθ hπ
  have hφU := phi_lt_extent hR hθ hπ
  have he := speed_extent hθ.ne' hp.ne'
  have hsp := speed_phi hp.ne'
  rw [closedCurve_trace f u R θ hR hθ hπ, long_trace _ _ θ hθ hπ]
  ext z
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp only [curve, ite_eq_left hx]⟩
    · let x := a / speed R θ
      have hxa : speed R θ * x = a := mul_div_cancel₀ a hs.ne'
      have hxI : x ∈ Icc (-extent R θ) (extent R θ) := by
        rcases ha with ha | ha
        all_goals constructor <;> nlinarith [ha.1, ha.2]
      refine ⟨x, hxI, ?_⟩
      by_cases hxB : x ∈ Icc (-phi R θ) (phi R θ)
      · have hax : a = -θ ∨ a = θ := by
          rcases ha with ha | ha
          · left
            have ht := mul_le_mul_of_nonneg_left hxB.1 hs.le
            nlinarith [ha.2]
          · right
            have ht := mul_le_mul_of_nonneg_left hxB.2 hs.le
            nlinarith [ha.1]
        rcases hax with hax | hax
        · have hx : x = -phi R θ := by nlinarith
          rw [hx]
          simp only [curve, ite_eq_left (show -phi R θ ∈ Icc (-phi R θ) (phi R θ) from ⟨le_rfl, by linarith⟩)]
          rw [hax]
          simpa only [red, mul_neg, speed_phi hp.ne'] using (join_neg f u R θ hp.ne').symm
        · have hx : x = phi R θ := by nlinarith
          rw [hx]
          simp only [curve, ite_eq_left (show phi R θ ∈ Icc (-phi R θ) (phi R θ) from ⟨by linarith, le_rfl⟩)]
          rw [hax]
          simpa only [red, speed_phi hp.ne'] using (join_pos f u R θ hp.ne').symm
      · simp only [curve, ite_eq_right hxB, red, hxa]
  · rintro ⟨x, hx, rfl⟩
    by_cases hxB : x ∈ Icc (-phi R θ) (phi R θ)
    · rw [curve, ite_eq_left hxB]
      exact Or.inl ⟨x, hxB, rfl⟩
    · rw [curve, ite_eq_right hxB]
      refine Or.inr ⟨speed R θ * x, ?_, rfl⟩
      have hlow := mul_le_mul_of_nonneg_left hx.1 hs.le
      have hhigh := mul_le_mul_of_nonneg_left hx.2 hs.le
      rcases not_and_or.mp hxB with hl | hr
      · left
        have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hl) hs
        constructor <;> nlinarith
      · right
        have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hr) hs
        constructor <;> nlinarith

end Splice
