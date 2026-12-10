module
public import Bernoulli.LocalContourMoments
public import Bernoulli.SaddleRegimes

/-! Gaussian main terms for the actual local contour moments. The n=0 case
is the term used to bound the normalization denominator. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set MeasureTheory
namespace Saddle

noncomputable def gaussianLocalMoment (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u b : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (f (u : ℂ)) / ((rate m : ℂ) * 2 * Real.pi * I) * gaussianMoment n b

theorem gaussianMoment_odd (n : ℕ) (hn : Odd n) (b : ℝ) : gaussianMoment n b = 0 := by
  simp only [gaussianMoment, gaussian, gaussian_odd_moment n hn b, Complex.ofReal_zero, mul_zero]

theorem gaussianMoment_even (k : ℕ) (b : ℝ) (hb : 0 < b) :
    gaussianMoment (2 * k) b = I * (-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) *
      (Real.sqrt (2 * Real.pi) : ℂ) * (b ^ (-((2 * k : ℕ) + 1 : ℝ) / 2) : ℝ) := by
  rw [gaussianMoment]
  change I ^ (2 * k + 1) * (((∫ x : ℝ, x ^ (2 * k) * Real.exp (-b * x ^ 2 / 2)) : ℝ) : ℂ) = _
  rw [gaussian_even_moment k b hb, pow_add, pow_mul, Complex.I_sq, pow_one]
  push_cast
  ring

theorem gaussianLocalMoment_zero (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ) (u b : ℝ) (hb : 0 < b) :
    gaussianLocalMoment rate m f u b 0 =
      Complex.exp (f (u : ℂ)) / ((rate m : ℂ) * 2 * Real.pi) *
        (Real.sqrt (2 * Real.pi) * b ^ (-(1 / 2 : ℝ)) : ℝ) := by
  have hh := gaussianMoment_even 0 b hb
  simp only [mul_zero, Nat.zero_sub, Nat.doubleFactorial, pow_zero, mul_one, Nat.cast_zero, zero_add] at hh
  rw [gaussianLocalMoment, hh]
  push_cast
  have hI := Complex.I_ne_zero
  field_simp

theorem gaussianLocalMoment_zero_norm (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u b : ℝ) (hb : 0 < b) (hr : 0 < rate m) :
    ‖gaussianLocalMoment rate m f u b 0‖ =
      Real.exp (f (u : ℂ)).re / (rate m * 2 * Real.pi) *
        (Real.sqrt (2 * Real.pi) * b ^ (-(1 / 2 : ℝ))) := by
  rw [gaussianLocalMoment_zero rate m f u b hb, norm_mul, norm_div, Complex.norm_exp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

theorem localMoment_gaussian_error (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u δ K Q b : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hb : 0 < b) (hr : 0 < rate m) (hcut : b * δ ^ 3 = 1) (hsmall : Q * δ ≤ 1 / 4)
    (hχ : ∀ x ∈ Icc (-δ) δ,
      |LocalDescent.correction f (u : ℂ) x| ≤ K * |x| ^ 2 ∧
      |LocalDescent.correctionSlope f (u : ℂ) x| ≤ K * |x|)
    (hrem : ∀ x ∈ Icc (-δ) δ,
      ‖f (LocalDescent.curve f u x) - f (u : ℂ) + (b : ℂ) * (x : ℂ) ^ 2 / 2‖ ≤ Q * b * |x| ^ 3)
    (n : ℕ) (hc : ContinuousOn (fun x => f (LocalDescent.curve f u x)) (Icc (-δ) δ)) :
    ‖localMoment rate m f u δ n - gaussianLocalMoment rate m f u b n‖ ≤
      Real.exp (f (u : ℂ)).re / (rate m * 2 * Real.pi) *
        localErrorConstant K Q n * b ^ (-((n : ℝ) + 2) / 2) := by
  have hcont : ContinuousOn (fun x => (LocalDescent.curve f u x - (u : ℂ)) ^ n *
      LocalDescent.velocity f u x * Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ))) (Icc (-δ) δ) :=
    ((((LocalDescent.curve_contDiff f u).continuous.sub continuous_const).pow n).continuousOn.mul
      (velocity_continuous f u).continuousOn).mul
      (Complex.continuous_exp.comp_continuousOn (hc.sub continuousOn_const))
  have hh := local_gaussian_error f u δ K Q b hδ hδ₁ hK hQ hb hcut hsmall hχ hrem n hcont
  rw [localMoment_factor, gaussianLocalMoment, ← mul_sub, norm_mul]
  have hn : ‖Complex.exp (f (u : ℂ)) / ((rate m : ℂ) * 2 * Real.pi * I)‖ =
      Real.exp (f (u : ℂ)).re / (rate m * 2 * Real.pi) := by
    simp only [norm_div, Complex.norm_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, norm_ofNat, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [hn]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

end Saddle
namespace CollisionTail

theorem SaddleCertificate.localMoment_error {T : Type} {S : ScaleData T}
    {phase : T → ℕ → ℂ → ℂ} {t : T} {m : ℕ} {K Q r : ℝ}
    (C : SaddleCertificate S phase t m K Q r) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hr₁ : r ≤ 1) (hδr : phaseCutoff (phase t m) ≤ r)
    (hδQ : Q * phaseCutoff (phase t m) ≤ 1 / 4)
    (hf : DifferentiableOn ℂ (phase t m) (ball 0 S.spatial.bounds.Rtwo)) (n : ℕ) :
    ‖Saddle.localMoment S.spatial.rate m (phase t m) (saddle (phase t m)) (phaseCutoff (phase t m)) n -
      Saddle.gaussianLocalMoment S.spatial.rate m (phase t m) (saddle (phase t m))
        (saddleCurvature (phase t m)) n‖ ≤
      Real.exp (phase t m (saddle (phase t m) : ℂ)).re / (S.spatial.rate m * 2 * Real.pi) *
        Saddle.localErrorConstant K Q n * (saddleCurvature (phase t m)) ^ (-((n : ℝ) + 2) / 2) := by
  have hδ : 0 < phaseCutoff (phase t m) := by rw [C.cutoff_eq]; exact Saddle.cutoff_pos _ C.curvature_pos
  apply Saddle.localMoment_gaussian_error _ _ _ _ _ _ _ _ hδ (hδr.trans hr₁) hK hQ C.curvature_pos
    (S.spatial.rate_pos m) (by rw [C.cutoff_eq]; exact Saddle.cutoff_cube _ C.curvature_pos) hδQ
  · intro x hx; exact C.correction x ((abs_le.mpr hx).trans hδr)
  · intro x hx; exact C.remainder x ((abs_le.mpr hx).trans hδr)
  · simpa only [uIcc_of_le (by linarith : -phaseCutoff (phase t m) ≤ phaseCutoff (phase t m))]
      using C.phase_continuousOn hδ.le hδr hf

end CollisionTail
