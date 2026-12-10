module

public import Bernoulli.CurveIntegral
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Every compact subset of an open half-plane fits in an open disk whose
closed disk remains in that half-plane. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Set

namespace Contour

theorem compact_halfplane_disk (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (a : ℝ) (ha : ∀ z ∈ K, a < z.re) :
    ∃ c : ℝ, ∃ R : ℝ, 0 < R ∧ K ⊆ ball (c : ℂ) R ∧
      ∀ z ∈ closedBall (c : ℂ) R, a < z.re := by
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne continuous_re.continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let h := (a + z₀.re) / 2
  let δ := z₀.re - h
  have hh : a < h := by dsimp [h]; linarith [ha z₀ hz₀]
  have hδ : 0 < δ := by dsimp [δ, h]; linarith [ha z₀ hz₀]
  let c := M ^ 2 / (2 * δ) + |h| + 1
  let R := c - h
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : 0 < R := by
    have hdiv : 0 ≤ M ^ 2 / (2 * δ) := by positivity
    have hh' := le_abs_self h
    dsimp [R, c]
    linarith
  have hlarge : M ^ 2 < 2 * c * δ := by
    have hneδ : 2 * δ ≠ 0 := by positivity
    have heq : (M ^ 2 / (2 * δ)) * (2 * δ) = M ^ 2 := div_mul_cancel₀ _ hneδ
    have hpos : 0 < (|h| + 1) * (2 * δ) := by positivity
    dsimp [c]
    nlinarith
  refine ⟨c, R, hR, ?_, ?_⟩
  · intro z hz
    have hm : z₀.re ≤ z.re := hmin hz
    have hn : ‖z‖ ≤ M := hM z hz
    have hMn : 0 ≤ M := (norm_nonneg z).trans hn
    have hsq : z.re ^ 2 + z.im ^ 2 ≤ M ^ 2 := by
      have he := Complex.sq_norm z
      rw [Complex.normSq_apply] at he
      nlinarith [norm_nonneg z]
    rw [mem_ball_iff_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hR.le).mp
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
    dsimp [R, δ] at *
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hm), sq_nonneg h]
  · intro z hz
    have hn := mem_closedBall_iff_norm.mp hz
    have hr := Complex.re_le_norm ((c : ℂ) - z)
    rw [norm_sub_rev] at hr
    simp only [Complex.sub_re, Complex.ofReal_re] at hr
    dsimp [R] at hn
    linarith

end Contour
