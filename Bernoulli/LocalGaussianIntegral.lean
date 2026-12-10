module
public import Bernoulli.GaussianPrefactor
public import Bernoulli.GaussianTail

/-! Uniform Gaussian approximation to every local moment (128)--(131), via a
cubic remainder and absolute Gaussian moments. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set MeasureTheory
namespace Saddle

noncomputable def normalizedMoment (f : ℂ → ℂ) (u δ : ℝ) (n : ℕ) : ℂ :=
  ∫ x in -δ..δ, (LocalDescent.curve f u x - (u : ℂ)) ^ n * LocalDescent.velocity f u x *
    Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ))
noncomputable def gaussianMoment (n : ℕ) (b : ℝ) : ℂ :=
  I ^ (n + 1) * (((∫ x : ℝ, x ^ n * gaussian b x) : ℝ) : ℂ)
noncomputable def localErrorConstant (K Q : ℝ) (n : ℕ) : ℝ :=
  polyErrorConstant K n * absMoment (n + 1) (1 / 4) +
    Q * absMoment (n + 3) (1 / 4) + absMoment (n + 3) (1 / 2)

theorem local_gaussian_error (f : ℂ → ℂ) (u δ K Q b : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hb : 0 < b)
    (hcut : b * δ ^ 3 = 1) (hsmall : Q * δ ≤ 1 / 4)
    (hχ : ∀ x ∈ Icc (-δ) δ,
      |LocalDescent.correction f (u : ℂ) x| ≤ K * |x| ^ 2 ∧
      |LocalDescent.correctionSlope f (u : ℂ) x| ≤ K * |x|)
    (hrem : ∀ x ∈ Icc (-δ) δ,
      ‖f (LocalDescent.curve f u x) - f (u : ℂ) + (b : ℂ) * (x : ℂ) ^ 2 / 2‖ ≤ Q * b * |x| ^ 3)
    (n : ℕ)
    (hc : ContinuousOn (fun x => (LocalDescent.curve f u x - (u : ℂ)) ^ n * LocalDescent.velocity f u x *
      Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ))) (Icc (-δ) δ)) :
    ‖normalizedMoment f u δ n - gaussianMoment n b‖ ≤
      localErrorConstant K Q n * b ^ (-((n : ℝ) + 2) / 2) := by
  let P := fun x => (LocalDescent.curve f u x - (u : ℂ)) ^ n * LocalDescent.velocity f u x *
    Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ))
  let G := fun x : ℝ => I ^ (n + 1) * (x : ℂ) ^ n * (gaussian b x : ℂ)
  let B := fun x => (polyErrorConstant K n * |x| ^ (n + 1) + Q * b * |x| ^ (n + 3)) * Real.exp (-b * x ^ 2 / 4)
  have hPG : ∀ x ∈ Icc (-δ) δ, ‖P x - G x‖ ≤ B x := by
    intro x hx
    have hax : |x| ≤ δ := abs_le.mpr hx
    exact integrand_error f u x K b Q _ hK hb.le hQ (hax.trans hδ₁) (hχ x hx).1 (hχ x hx).2
      ((mul_le_mul_of_nonneg_left hax hQ).trans hsmall) (hrem x hx) n
  have hBint : IntervalIntegrable B volume (-δ) δ := by
    have hBcont : Continuous B := by dsimp [B]; fun_prop
    exact hBcont.intervalIntegrable _ _
  have hPint : IntervalIntegrable P volume (-δ) δ := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (show -δ ≤ δ by linarith)] using hc
  have hGcont : Continuous G := by dsimp [G, gaussian]; fun_prop
  have hGint : IntervalIntegrable G volume (-δ) δ := hGcont.intervalIntegrable _ _
  have herror : ‖(∫ x in -δ..δ, P x) - (∫ x in -δ..δ, G x)‖ ≤ ∫ x in -δ..δ, B x := by
    rw [← intervalIntegral.integral_sub hPint hGint]
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ hBint
    exact Filter.Eventually.of_forall (fun x hx => hPG x ⟨hx.1.le, hx.2⟩)
  have hBbound : (∫ x in -δ..δ, B x) ≤
      polyErrorConstant K n * absMoment (n + 1) (b / 4) +
        Q * b * absMoment (n + 3) (b / 4) := by
    have hBsplit : B = fun x => polyErrorConstant K n * (|x| ^ (n + 1) * Real.exp (-(b / 4) * x ^ 2)) +
        (Q * b) * (|x| ^ (n + 3) * Real.exp (-(b / 4) * x ^ 2)) := by
      funext x
      dsimp [B]
      have he : -b * x ^ 2 / 4 = -(b / 4) * x ^ 2 := by ring
      rw [he]
      ring
    rw [hBsplit, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (gaussian_abs_interval_le (n + 1) (b / 4) δ (by positivity) hδ.le)
          (show 0 ≤ polyErrorConstant K n by dsimp [polyErrorConstant]; positivity))
        (mul_le_mul_of_nonneg_left (gaussian_abs_interval_le (n + 3) (b / 4) δ (by positivity) hδ.le) (by positivity))
    · exact ((gaussian_abs_pow_integrable (n + 1) (b / 4) (by positivity)).const_mul _).intervalIntegrable
    · exact ((gaussian_abs_pow_integrable (n + 3) (b / 4) (by positivity)).const_mul _).intervalIntegrable
  have hGtrunc : (∫ x in -δ..δ, G x) = I ^ (n + 1) * (((∫ x in -δ..δ, x ^ n * gaussian b x) : ℝ) : ℂ) := by
    simp only [G, mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have htail : ‖(∫ x in -δ..δ, G x) - gaussianMoment n b‖ ≤ b * absMoment (n + 3) (b / 2) := by
    rw [hGtrunc, gaussianMoment, ← mul_sub, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact gaussian_truncation_error n b δ hb hδ hcut
  have htotal : ‖normalizedMoment f u δ n - gaussianMoment n b‖ ≤
      polyErrorConstant K n * absMoment (n + 1) (b / 4) + Q * b * absMoment (n + 3) (b / 4) +
        b * absMoment (n + 3) (b / 2) := by
    have ht := norm_add_le ((∫ x in -δ..δ, P x) - (∫ x in -δ..δ, G x))
      ((∫ x in -δ..δ, G x) - gaussianMoment n b)
    rw [sub_add_sub_cancel] at ht
    exact ht.trans (add_le_add (herror.trans hBbound) htail)
  have h₄ : b / 4 = b * (1 / 4) := by ring
  have h₂ : b / 2 = b * (1 / 2) := by ring
  rw [h₄, h₂, absMoment_scaling _ b _ hb (by norm_num),
    absMoment_scaling _ b _ hb (by norm_num), absMoment_scaling _ b _ hb (by norm_num)] at htotal
  push_cast at htotal
  have hpow : b * b ^ (-((n : ℝ) + 4) / 2) = b ^ (-((n : ℝ) + 2) / 2) := by
    calc
      _ = b ^ (1 : ℝ) * b ^ (-((n : ℝ) + 4) / 2) := by rw [Real.rpow_one]
      _ = b ^ ((1 : ℝ) + -((n : ℝ) + 4) / 2) := (Real.rpow_add hb _ _).symm
      _ = _ := by congr 1; ring
  have he₁ : -((n : ℝ) + 1 + 1) / 2 = -((n : ℝ) + 2) / 2 := by ring
  have he₃ : -((n : ℝ) + 3 + 1) / 2 = -((n : ℝ) + 4) / 2 := by ring
  rw [he₁, he₃] at htotal
  convert htotal using 1
  dsimp [localErrorConstant]
  rw [← hpow]
  ring

end Saddle
