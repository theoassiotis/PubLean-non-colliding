module
public import Bernoulli.GaussianPointwise
public import Bernoulli.GaussianMoments

/-! A moment bound for Gaussian truncation at the curvature cutoff. Cubic
Markov domination yields exactly the extra half-power needed in (128)--(131). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Real Set MeasureTheory
namespace Saddle

theorem gaussian_abs_interval_le (n : ℕ) (b δ : ℝ) (hb : 0 < b) (hδ : 0 ≤ δ) :
    (∫ x in -δ..δ, |x| ^ n * Real.exp (-b * x ^ 2)) ≤ absMoment n b := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral (gaussian_abs_pow_integrable n b hb) (Filter.Eventually.of_forall (fun _ => by positivity))

theorem gaussian_truncation_error (n : ℕ) (b δ : ℝ) (hb : 0 < b) (hδ : 0 < δ)
    (hcut : b * δ ^ 3 = 1) :
    |(∫ x in -δ..δ, x ^ n * gaussian b x) - (∫ x : ℝ, x ^ n * gaussian b x)| ≤
      b * absMoment (n + 3) (b / 2) := by
  let g := fun x : ℝ => x ^ n * gaussian b x
  let B := fun x : ℝ => b * (|x| ^ (n + 3) * gaussian b x)
  have hg : Integrable g := by
    convert gaussian_pow_integrable n (b / 2) (half_pos hb) using 1
    funext x
    dsimp [g, gaussian]
    congr 2
    ring
  have hB : Integrable B := by
    convert (gaussian_abs_pow_integrable (n + 3) (b / 2) (half_pos hb)).const_mul b using 1
    funext x
    dsimp [B, gaussian]
    congr 3
    ring
  have hbound : ∀ x ∈ (Icc (-δ) δ)ᶜ, ‖g x‖ ≤ B x := by
    intro x hx
    have hx' : δ ≤ |x| := by
      by_contra hh
      exact hx (abs_le.mp (le_of_lt (lt_of_not_ge hh)))
    have hc : 1 ≤ b * |x| ^ 3 := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hx' 3) hb.le
      rwa [hcut] at hh
    have hm := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ |x| ^ n * gaussian b x by exact mul_nonneg (pow_nonneg (abs_nonneg x) n) (Real.exp_pos _).le)
    dsimp [g, B]
    rw [abs_mul, abs_pow, abs_of_pos (show 0 < gaussian b x from Real.exp_pos _)]
    rw [pow_add]
    nlinarith
  have ht : ‖∫ x in (Icc (-δ) δ)ᶜ, g x‖ ≤ ∫ x in (Icc (-δ) δ)ᶜ, B x := by
    apply norm_integral_le_of_norm_le hB.integrableOn
    filter_upwards [ae_restrict_mem (measurableSet_Icc.compl)] with x hx
    exact hbound x hx
  have ht' : (∫ x in (Icc (-δ) δ)ᶜ, B x) ≤ b * absMoment (n + 3) (b / 2) := by
    have hh := setIntegral_le_integral (s := (Icc (-δ) δ)ᶜ) hB
      (Filter.Eventually.of_forall (fun x => show 0 ≤ B x by dsimp [B, gaussian]; positivity))
    convert hh using 1
    rw [show B = fun x => b * (|x| ^ (n + 3) * Real.exp (-(b / 2) * x ^ 2)) by
      funext x; dsimp [B, gaussian]; congr 3; ring, integral_const_mul]
    rfl
  have hdecomp := integral_add_compl (s := Icc (-δ) δ) measurableSet_Icc hg
  have heq : (∫ x in -δ..δ, g x) - (∫ x : ℝ, g x) = -(∫ x in (Icc (-δ) δ)ᶜ, g x) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    linarith
  change ‖(∫ x in -δ..δ, g x) - (∫ x : ℝ, g x)‖ ≤ _
  rw [heq, norm_neg]
  exact ht.trans ht'

end Saddle
