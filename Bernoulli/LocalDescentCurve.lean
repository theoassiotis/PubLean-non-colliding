module

public import Bernoulli.LocalDescentEstimate

/-! A uniform radius giving Definition 2.5 for the exact local curve. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Filter Set
open scoped Topology ContDiff

namespace LocalDescent

theorem curve_distance (f : ℂ → ℂ) (u θ K : ℝ) (hK : 0 ≤ K) (hθ : |θ| ≤ 1)
    (hχ : |correction f (u : ℂ) θ| ≤ K * |θ| ^ 2) :
    ‖curve f u θ - (u : ℂ)‖ ≤ (1 + K) * |θ| := by
  have heq : curve f u θ - (u : ℂ) = I * (θ : ℂ) + (correction f (u : ℂ) θ : ℂ) := by
    unfold curve; ring
  rw [heq]
  have h := norm_add_le (I * (θ : ℂ)) (correction f (u : ℂ) θ : ℂ)
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
  have hs : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
  nlinarith [mul_le_mul_of_nonneg_left hs hK]

theorem curve_isCurve (f g g₁ g₂ : ℂ → ℂ) (u R K H V b ε : ℝ)
    (hR : 0 < R) (hK : 0 ≤ K) (hH : 0 ≤ H) (hV : 0 < V)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hu : |u| < R / 4) (hεR : (1 + K) * ε ≤ R / 4)
    (hB : 0 < H * (1 + K) ^ 3 + 2 * K ^ 2)
    (hεB : ε ≤ (4 * (H * (1 + K) ^ 3 + 2 * K ^ 2))⁻¹)
    (hcrit : iteratedDeriv 1 f (u : ℂ) = 0)
    (hzero : g (u : ℂ) = 0) (hcurv : g₁ (u : ℂ) = (b : ℂ))
    (hb : V / 2 ≤ b) (hb' : b ≤ 2 * V)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hdf : ∀ w ∈ ball 0 R, HasDerivAt f (g w) w)
    (hd : ∀ w ∈ ball 0 R, HasDerivAt g (g₁ w) w)
    (hd₁ : ∀ w ∈ ball 0 R, HasDerivAt g₁ (g₂ w) w)
    (hbound : ∀ w ∈ ball 0 R, ‖g₂ w‖ ≤ H * V)
    (hχ : ∀ θ, |θ| < ε → |correction f (u : ℂ) θ| ≤ K * |θ| ^ 2)
    (hχ₁ : ∀ θ, |θ| < ε → |correctionSlope f (u : ℂ) θ| ≤ K * |θ|) :
    Descent.IsCurve (Ioo (-ε) ε) (ball (u : ℂ) ε) f (curve f u) 0 := by
  let I := Ioo (-ε) ε
  let Ω := ball (u : ℂ) ε
  let C := curve f u
  let B := H * (1 + K) ^ 3 + 2 * K ^ 2
  have hθabs (θ : ℝ) (hθ : θ ∈ I) : |θ| < ε := abs_lt.mpr hθ
  have hD (θ : ℝ) (hθ : θ ∈ I) :
      closedBall (u : ℂ) ‖C θ - (u : ℂ)‖ ⊆ ball 0 R := by
    intro w hw
    have hn : ‖w - (u : ℂ)‖ ≤ ‖C θ - (u : ℂ)‖ := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have hc := curve_distance f u θ K hK ((hθabs θ hθ).le.trans hε₁) (hχ θ (hθabs θ hθ))
    have hce : (1 + K) * |θ| ≤ R / 4 :=
      (mul_le_mul_of_nonneg_left (hθabs θ hθ).le (by positivity)).trans hεR
    have hwu : ‖w‖ ≤ ‖w - (u : ℂ)‖ + |u| := by
      simpa only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] using
        norm_add_le (w - (u : ℂ)) (u : ℂ)
    rw [mem_ball_iff_norm, sub_zero]
    change ‖curve f u θ - (u : ℂ)‖ ≤ _ at hc
    change ‖w - (u : ℂ)‖ ≤ ‖curve f u θ - (u : ℂ)‖ at hn
    linarith
  have hCin (θ : ℝ) (hθ : θ ∈ I) : C θ ∈ ball 0 R :=
    hD θ hθ (by simp only [mem_closedBall, dist_eq_norm, le_refl])
  have hder (θ : ℝ) (hθ : θ ∈ I) : HasDerivAt (Descent.height f C)
      (g (C θ) * velocity f u θ).re θ :=
    height_hasDerivAt f g u θ (hdf _ (hCin θ hθ))
  have herr (θ : ℝ) (hθ : θ ∈ I) :
      |deriv (Descent.height f C) θ + b * θ| ≤ B * V * |θ| ^ 2 := by
    rw [(hder θ hθ).deriv]
    have h := height_error f g g₁ g₂ u θ K (H * V) b (ball 0 R) hK (by positivity)
      (by linarith) ((hθabs θ hθ).le.trans hε₁) (hχ θ (hθabs θ hθ))
      (hχ₁ θ (hθabs θ hθ)) (hD θ hθ) hd hd₁ hbound hzero hcurv
    have hbK := mul_le_mul_of_nonneg_right hb' (sq_nonneg K)
    have hmul := mul_le_mul_of_nonneg_right hbK (sq_nonneg |θ|)
    dsimp only [B]
    nlinarith
  have hsmall (θ : ℝ) (hθ : θ ∈ I) : B * |θ| ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left ((hθabs θ hθ).le.trans hεB) hB.le
    have heq : B * (4 * B)⁻¹ = 1 / 4 := by
      have hn : B ≠ 0 := hB.ne'
      field_simp
    rw [heq] at h
    exact h
  have hsmooth (θ : ℝ) (hθ : θ ∈ I) : ContDiffAt ℝ 1 (Descent.height f C) θ := by
    have hfC : ContDiffAt ℂ 1 f (C θ) :=
      (hf.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (hCin θ hθ))
    exact Complex.reCLM.contDiff.contDiffAt.comp θ
      ((hfC.restrict_scalars ℝ).comp θ ((curve_contDiff f u).of_le (by simp)).contDiffAt)
  let S := Descent.segment I Ω C 0
  have hsub : S ⊆ I := (Descent.segment_subset I Ω C 0).trans inter_subset_left
  refine ⟨ordConnected_Ioo, (curve_contDiff f u).continuous.continuousOn,
    (curve_injective f u).injOn, ?_, ?_, ∅, countable_empty, empty_subset _, ?_, ?_, ?_⟩
  · refine ⟨⟨by linarith, hε⟩, ?_⟩
    change curve f u 0 ∈ ball (u : ℂ) ε
    rw [curve_zero f u hcrit]
    exact mem_ball_self hε
  · intro a ha c hc
    apply ContDiffOn.absolutelyContinuousOnInterval
    intro θ hθ
    have hS := (Descent.segment_ordConnected I Ω C 0).uIcc_subset ha hc hθ
    exact (hsmooth θ (hsub hS)).contDiffWithinAt
  · intro θ hθ
    exact (hder θ (hsub (interior_subset hθ.1))).differentiableAt
  · intro θ hθ hneg
    have hθI := hsub (interior_subset hθ.1)
    have he := (abs_le.mp (herr θ hθI)).1
    have hm := mul_le_mul_of_nonneg_right (hsmall θ hθI)
      (show 0 ≤ V * |θ| by positivity)
    rw [abs_of_neg hneg] at he hm
    have hbmul := mul_le_mul_of_nonneg_right hb (neg_pos.mpr hneg).le
    nlinarith
  · intro θ hθ hpos
    have hθI := hsub (interior_subset hθ.1)
    have he := (abs_le.mp (herr θ hθI)).2
    have hm := mul_le_mul_of_nonneg_right (hsmall θ hθI)
      (show 0 ≤ V * |θ| by positivity)
    rw [abs_of_pos hpos] at he hm
    have hbmul := mul_le_mul_of_nonneg_right hb hpos.le
    nlinarith

end LocalDescent
