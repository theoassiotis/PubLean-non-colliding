module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic

/-! Absolute Gaussian moments and exact signed moments. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Real Set MeasureTheory
namespace Saddle

noncomputable def absMoment (n : ℕ) (c : ℝ) : ℝ :=
  ∫ x : ℝ, |x| ^ n * Real.exp (-c * x ^ 2)

theorem gaussian_pow_integrable (n : ℕ) (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-c * x ^ 2)) := by
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hc
    (show (-1 : ℝ) < (n : ℝ) by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)

theorem gaussian_abs_pow_integrable (n : ℕ) (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-c * x ^ 2)) := by
  have h := (gaussian_pow_integrable n c hc).norm
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)] using h

theorem absMoment_nonneg (n : ℕ) (c : ℝ) : 0 ≤ absMoment n c :=
  integral_nonneg (fun _ => by positivity)

theorem absMoment_eq (n : ℕ) (c : ℝ) (hc : 0 < c) :
    absMoment n c = c ^ (-((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ))
    (by norm_num) (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith) hc
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  have habs : absMoment n c = ∫ x : ℝ, (fun y => y ^ n * Real.exp (-c * y ^ 2)) |x| := by
    unfold absMoment
    congr 1
    funext x
    dsimp only
    rw [sq_abs]
  rw [habs, integral_comp_abs (f := fun y : ℝ => y ^ n * Real.exp (-c * y ^ 2)), h]
  ring

theorem absMoment_scaling (n : ℕ) (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    absMoment n (b * c) = b ^ (-((n : ℝ) + 1) / 2) * absMoment n c := by
  rw [absMoment_eq n (b * c) (mul_pos hb hc), absMoment_eq n c hc, Real.mul_rpow hb.le hc.le]
  ring

end Saddle

namespace Saddle

theorem gaussian_even_moment (k : ℕ) (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, x ^ (2 * k) * Real.exp (-b * x ^ 2 / 2)) =
      ((2 * k - 1).doubleFactorial : ℝ) * Real.sqrt (2 * Real.pi) *
        b ^ (-((2 * k : ℕ) + 1 : ℝ) / 2) := by
  have hc : 0 < b / 2 := half_pos hb
  have heven : Even (2 * k) := even_two_mul k
  have hi : (∫ x : ℝ, x ^ (2 * k) * Real.exp (-b * x ^ 2 / 2)) = absMoment (2 * k) (b / 2) := by
    unfold absMoment
    apply integral_congr_ae
    filter_upwards with x
    rw [heven.pow_abs]
    congr 2
    ring
  rw [hi, absMoment_eq (2 * k) (b / 2) hc]
  have hexp : -((2 * k : ℕ) + 1 : ℝ) / 2 = -((k : ℝ) + 1 / 2) := by push_cast; ring
  have harg : ((2 * k : ℕ) + 1 : ℝ) / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
  rw [hexp, harg, Real.Gamma_nat_add_half, Real.div_rpow hb.le (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have htwo : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

theorem gaussian_odd_moment (n : ℕ) (hn : Odd n) (b : ℝ) :
    (∫ x : ℝ, x ^ n * Real.exp (-b * x ^ 2 / 2)) = 0 := by
  have h := Measure.integral_comp_mul_left (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2 / 2)) (-1)
  simp only [one_mul, hn.neg_pow, neg_sq, neg_mul, integral_neg, inv_neg, inv_one,
    abs_neg, abs_one, one_smul] at h
  simp only [neg_mul]
  linarith

end Saddle
