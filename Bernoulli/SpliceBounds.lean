module
public import Bernoulli.SpliceAnalyticData
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform small-angle bounds for the local segment and shifted circle. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
namespace CollisionTail

noncomputable def Bounds.spliceDisk (b : Bounds) := min b.Rtwo (min b.L b.U⁻¹)
noncomputable def Bounds.spliceGap (b : Bounds) :=
  min (b.shiftRadius / 8) (min (b.spliceDisk / 16) (b.Rcircle / 16))
noncomputable def Bounds.spliceAngle (b : Bounds) (M₁ M₂ ε : ℝ) :=
  min (Real.pi / 2) (min (M₂⁻¹ / b.Rcircle)
    (min (ε / ((1 + 2 * M₁ * M₂ ^ 3) * b.Rcircle))
      (b.spliceGap / ((1 + 2 * M₁ * M₂ ^ 3) * b.Rcircle))))

theorem Bounds.spliceDisk_pos (b : Bounds) : 0 < b.spliceDisk :=
  lt_min b.Rtwo_pos (lt_min b.L_pos (inv_pos.mpr b.U_pos))
theorem Bounds.spliceGap_pos (b : Bounds) : 0 < b.spliceGap := by
  have hs := b.shiftRadius_pos
  dsimp [spliceGap]
  exact lt_min (by positivity) (lt_min (div_pos b.spliceDisk_pos (by norm_num))
    (div_pos b.Rcircle_pos (by norm_num)))
theorem Bounds.spliceAngle_pos (b : Bounds) (M₁ M₂ ε : ℝ)
    (hM₁ : 0 < M₁) (hM₂ : 1 ≤ M₂) (hε : 0 < ε) : 0 < b.spliceAngle M₁ M₂ ε := by
  have hR := b.Rcircle_pos
  have hd := b.spliceGap_pos
  have hp := Real.pi_pos
  have hM₂pos : 0 < M₂ := zero_lt_one.trans_le hM₂
  dsimp [spliceAngle]
  positivity

end CollisionTail
namespace Splice

theorem circle_norm_le (c R a : ℝ) (hR : 0 ≤ R) :
    ‖Descent.circle c R a‖ ≤ |c| + 2 * R * |a| := by
  have hcos : |1 - Real.cos a| ≤ |a| := by
    simpa only [Real.cos_zero, sub_zero, abs_sub_comm] using Real.abs_cos_sub_cos_le a 0
  have hsin : |Real.sin a| ≤ |a| := Real.abs_sin_le_abs
  have h := norm_add_le (c : ℂ) ((R : ℂ) * ((1 - (Real.cos a : ℂ)) + I * (Real.sin a : ℂ)))
  have hh := norm_add_le (1 - (Real.cos a : ℂ)) (I * (Real.sin a : ℂ))
  simp only [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs] at h hh
  rw [abs_of_nonneg hR] at h
  have hc : ‖Descent.circle c R a‖ ≤ |c| + R * ‖((1 - Real.cos a : ℝ) : ℂ) + I * (Real.sin a : ℂ)‖ := by
    simpa only [Descent.circle, Complex.ofReal_sub, Complex.ofReal_one] using h
  nlinarith [mul_le_mul_of_nonneg_left (hh.trans (add_le_add hcos hsin)) hR]

structure SmallAngleData (b : CollisionTail.Bounds) (f : ℂ → ℂ) (u θ ε : ℝ) : Prop where
  angle_pos : 0 < θ
  angle_lt : θ < Real.pi / 2
  phi_pos : 0 < phi b.Rcircle θ
  phi_lt : phi b.Rcircle θ < ε
  center_small : |center f u b.Rcircle θ| < 3 * b.spliceGap
  center_admissible : |center f u b.Rcircle θ| < b.shiftRadius
  gap_radius : 6 * b.spliceGap < b.Rcircle
  blue_ball : ∀ x ∈ Icc (-phi b.Rcircle θ) (phi b.Rcircle θ), LocalDescent.curve f u x ∈ ball (u : ℂ) ε
  blue_small : ∀ x ∈ Icc (-phi b.Rcircle θ) (phi b.Rcircle θ), ‖LocalDescent.curve f u x‖ < 2 * b.spliceGap
  blue_disk : ∀ x ∈ Icc (-phi b.Rcircle θ) (phi b.Rcircle θ), ‖LocalDescent.curve f u x‖ < b.spliceDisk
  short_disk : ∀ x ∈ Icc (-θ) θ, ‖Descent.circle (center f u b.Rcircle θ) b.Rcircle x‖ < b.spliceDisk

theorem smallAngleData (b : CollisionTail.Bounds) (f : ℂ → ℂ) (u M₁ M₂ ε θ : ℝ)
    (hM₁ : 0 < M₁) (hM₂ : 1 ≤ M₂) (_hε : 0 < ε)
    (hu : |u| < b.spliceGap) (hθ : 0 < θ) (hθC : θ < b.spliceAngle M₁ M₂ ε)
    (C : CollisionTail.LocalCurveCertificate f (u : ℂ) M₁ M₂ ε) :
    SmallAngleData b f u θ ε := by
  let R := b.Rcircle
  let d := b.spliceGap
  let K := 2 * M₁ * M₂ ^ 3
  let A := 1 + K
  have hR : 0 < R := b.Rcircle_pos
  have hd : 0 < d := b.spliceGap_pos
  have hK : 0 < K := by dsimp [K]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hM₂pos : 0 < M₂ := zero_lt_one.trans_le hM₂
  have hπ : θ < Real.pi / 2 := hθC.trans_le (min_le_left _ _)
  have hπ' : θ < Real.pi := by linarith [Real.pi_pos]
  have hθM : R * θ < M₂⁻¹ := by
    have hh := hθC.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have ht := (lt_div_iff₀ hR).mp hh
    nlinarith
  have hθε : A * R * θ < ε := by
    have hh := hθC.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith [(lt_div_iff₀ (mul_pos hA hR)).mp hh]
  have hθd : A * R * θ < d := by
    have hh := hθC.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [(lt_div_iff₀ (mul_pos hA hR)).mp hh]
  have hRθ : R * θ < d := by dsimp [A] at hθd; nlinarith
  have hφ := phi_pos hR hθ hπ'
  have hφθ : phi R θ ≤ R * θ := mul_le_mul_of_nonneg_left (Real.sin_le hθ.le) hR.le
  have hφM : phi R θ ≤ M₂⁻¹ := hφθ.trans hθM.le
  have hφ₁ : phi R θ ≤ 1 := hφM.trans ((inv_le_one₀ hM₂pos).mpr hM₂)
  have hdiff (x : ℝ) (hx : x ∈ Icc (-phi R θ) (phi R θ)) :
      ‖LocalDescent.curve f u x - (u : ℂ)‖ < ε ∧ ‖LocalDescent.curve f u x - (u : ℂ)‖ < d := by
    have hax : |x| ≤ phi R θ := abs_le.mpr hx
    have hc := (C.correction_bounds x (hax.trans hφM)).1
    have he := LocalDescent.curve_distance f u x K hK.le (hax.trans hφ₁) hc
    have hAR := mul_le_mul_of_nonneg_left (hax.trans hφθ) hA.le
    constructor <;> nlinarith
  have hblue (x : ℝ) (hx : x ∈ Icc (-phi R θ) (phi R θ)) : ‖LocalDescent.curve f u x‖ < 2 * d := by
    have hn := norm_add_le (LocalDescent.curve f u x - (u : ℂ)) (u : ℂ)
    simp only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at hn
    linarith [(hdiff x hx).2]
  have hχ : |LocalDescent.correction f (u : ℂ) (phi R θ)| < d := by
    have hh := Complex.abs_re_le_norm (LocalDescent.curve f u (phi R θ) - (u : ℂ))
    simp only [LocalDescent.curve, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hh
    have hcomp := (hdiff (phi R θ) ⟨by linarith, le_rfl⟩).2
    simpa using hh.trans_lt hcomp
  have hcos : |1 - Real.cos θ| ≤ θ := by
    simpa only [Real.cos_zero, sub_zero, abs_sub_comm, abs_of_pos hθ]
      using Real.abs_cos_sub_cos_le θ 0
  have hc : |center f u R θ| < 3 * d := by
    have h₁ := abs_add_le (u + LocalDescent.correction f (u : ℂ) (phi R θ)) (-(R * (1 - Real.cos θ)))
    simp only [← sub_eq_add_neg, abs_neg] at h₁
    have h₂ := abs_add_le u (LocalDescent.correction f (u : ℂ) (phi R θ))
    rw [abs_mul, abs_of_pos hR] at h₁
    have hm := mul_le_mul_of_nonneg_left hcos hR.le
    dsimp only [center]
    linarith
  have hdshift : d ≤ b.shiftRadius / 8 := min_le_left _ _
  have hdρ : d ≤ b.spliceDisk / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hdR : d ≤ R / 16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hθ, hπ, hφ, ?_, hc, ?_, ?_, ?_, hblue, ?_, ?_⟩
  · dsimp [A] at hθε
    nlinarith
  · exact hc.trans (by linarith)
  · linarith
  · intro x hx
    rw [mem_ball_iff_norm]
    exact (hdiff x hx).1
  · intro x hx
    exact (hblue x hx).trans (by linarith)
  · intro x hx
    have hn := circle_norm_le (center f u R θ) R x hR.le
    have hax : |x| ≤ θ := abs_le.mpr hx
    have hm := mul_le_mul_of_nonneg_left hax (by positivity : 0 ≤ 2 * R)
    linarith

end Splice
