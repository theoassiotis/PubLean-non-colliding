module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

/-! Normalized logarithmic phases and their actual iterated derivatives. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Filter
open scoped Topology

namespace LogPhase

noncomputable def atom (a : ℝ) (w : ℂ) : ℂ := Complex.log (1 - w / (a : ℂ))

theorem argument_slitPlane (a : ℝ) (w : ℂ) (hw : ‖w‖ < |a|) :
    1 - w / (a : ℂ) ∈ Complex.slitPlane := by
  have ha : a ≠ 0 := by intro h; simp only [h, abs_zero] at hw; exact (not_lt_of_ge (norm_nonneg w)) hw
  have hn : ‖w / (a : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_lt_one (abs_pos.mpr ha)]
    exact hw
  apply Or.inl
  simp only [Complex.sub_re, Complex.one_re]
  linarith [Complex.re_le_norm (w / (a : ℂ))]

theorem denominator_ne_zero (a : ℝ) (w : ℂ) (hw : ‖w‖ < |a|) : (a : ℂ) - w ≠ 0 := by
  intro h
  have heq : w = (a : ℂ) := (sub_eq_zero.mp h).symm
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hw
  exact lt_irrefl _ hw

theorem atom_hasDerivAt (a : ℝ) (w : ℂ) (hw : ‖w‖ < |a|) :
    HasDerivAt (atom a) (-(a - w)⁻¹) w := by
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by intro h; simp only [h, abs_zero] at hw; exact (not_lt_of_ge (norm_nonneg w)) hw)
  have hd := denominator_ne_zero a w hw
  have hg : 1 - w / (a : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (argument_slitPlane a w hw)
  change HasDerivAt (fun z => Complex.log (1 - z / (a : ℂ))) (-(a - w)⁻¹) w
  convert! (Complex.hasDerivAt_log (argument_slitPlane a w hw)).comp w
    (((hasDerivAt_id w).div_const (a : ℂ)).const_sub 1) using 1
  field_simp

noncomputable def phase {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ) (w : ℂ) : ℂ :=
  (linear : ℂ) * w + ∑ i, (weight i : ℂ) * atom (pole i) w

/-- Explicit candidate for derivative number n+1. -/
noncomputable def jet {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ)
    (n : ℕ) (w : ℂ) : ℂ :=
  (if n = 0 then (linear : ℂ) else 0) -
    (n.factorial : ℂ) * ∑ i, (weight i : ℂ) * ((pole i : ℂ) - w)⁻¹ ^ (n + 1)

theorem phase_hasDerivAt {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ)
    (w : ℂ) (hw : ∀ i, ‖w‖ < |pole i|) :
    HasDerivAt (phase linear pole weight) (jet linear pole weight 0 w) w := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (atom_hasDerivAt (pole i) w (hw i)).const_mul (weight i : ℂ))
  change HasDerivAt (fun z => (linear : ℂ) * z + ∑ i, (weight i : ℂ) * atom (pole i) z) _ w
  convert! (((hasDerivAt_id w).const_mul (linear : ℂ)).add hsum) using 1
  simp [jet, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem inv_power_hasDerivAt (a : ℂ) (n : ℕ) (w : ℂ) (hw : a - w ≠ 0) :
    HasDerivAt (fun z => (a - z)⁻¹ ^ (n + 1))
      ((n + 1 : ℕ) * (a - w)⁻¹ ^ (n + 2)) w := by
  have hi : HasDerivAt (fun z => (a - z)⁻¹) ((a - w)⁻¹ ^ 2) w := by
    convert! ((hasDerivAt_id w).const_sub a).inv hw using 1
    simp [one_div, inv_pow]
  convert! hi.pow (n + 1) using 1
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

theorem jet_hasDerivAt {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ)
    (n : ℕ) (w : ℂ) (hw : ∀ i, (pole i : ℂ) - w ≠ 0) :
    HasDerivAt (jet linear pole weight n) (jet linear pole weight (n + 1) w) w := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (inv_power_hasDerivAt (pole i) n w (hw i)).const_mul (weight i : ℂ))
  change HasDerivAt (fun z => (if n = 0 then (linear : ℂ) else 0) -
    (n.factorial : ℂ) * ∑ i, (weight i : ℂ) * ((pole i : ℂ) - z)⁻¹ ^ (n + 1)) _ w
  convert! (hsum.const_mul (n.factorial : ℂ)).const_sub
    (if n = 0 then (linear : ℂ) else 0) using 1
  simp only [jet, Nat.add_one_ne_zero, ite_false, zero_sub, Nat.factorial_succ, Nat.cast_mul]
  have hs : (∑ i, (weight i : ℂ) * ((n + 1 : ℕ) * ((pole i : ℂ) - w)⁻¹ ^ (n + 2))) =
      ((n + 1 : ℕ) : ℂ) * ∑ i, (weight i : ℂ) * ((pole i : ℂ) - w)⁻¹ ^ (n + 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring

theorem iteratedDeriv_phase {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ)
    (R : ℝ) (hp : ∀ i, R ≤ |pole i|) (n : ℕ) {w : ℂ} (hw : w ∈ ball 0 R) :
    iteratedDeriv (n + 1) (phase linear pole weight) w = jet linear pole weight n w := by
  have hwn : ‖w‖ < R := by simpa only [mem_ball_iff_norm, sub_zero] using hw
  induction n generalizing w with
  | zero =>
    rw [iteratedDeriv_one]
    exact (phase_hasDerivAt linear pole weight w (fun i => hwn.trans_le (hp i))).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv (n + 1) (phase linear pole weight) =ᶠ[𝓝 w] jet linear pole weight n := by
      filter_upwards [isOpen_ball.mem_nhds hw] with z hz
      exact ih hz (by simpa only [mem_ball_iff_norm, sub_zero] using hz)
    rw [heq.deriv_eq]
    exact (jet_hasDerivAt linear pole weight n w
      (fun i => denominator_ne_zero (pole i) w (hwn.trans_le (hp i)))).deriv

theorem phase_differentiableOn {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ)
    (R : ℝ) (hp : ∀ i, R ≤ |pole i|) :
    DifferentiableOn ℂ (phase linear pole weight) (ball 0 R) := by
  intro w hw
  have hwn : ‖w‖ < R := by simpa only [mem_ball_iff_norm, sub_zero] using hw
  exact (phase_hasDerivAt linear pole weight w (fun i => hwn.trans_le (hp i))).differentiableAt.differentiableWithinAt

@[simp] theorem phase_zero {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ) :
    phase linear pole weight 0 = 0 := by simp [phase, atom]

/-- Uniform separation of all shifted poles from the half-radius disk. -/
theorem inverse_bound (a R : ℝ) (hR : 0 < R) (hp : R ≤ |a|)
    (w : ℂ) (hw : ‖w‖ ≤ R / 2) : ‖((a : ℂ) - w)⁻¹‖ ≤ 2 / R := by
  have hnorm := norm_sub_norm_le (a : ℂ) w
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hlo : R / 2 ≤ ‖(a : ℂ) - w‖ := by linarith
  rw [norm_inv]
  calc
    _ ≤ (R / 2)⁻¹ := (inv_le_inv₀ ((half_pos hR).trans_le hlo) (half_pos hR)).mpr hlo
    _ = 2 / R := by field_simp

/-- The estimate preceding the endpoint-window conversion in Proposition 2.3(iii). -/
theorem jet_norm_bound {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ)
    (R : ℝ) (hR : 0 < R) (hp : ∀ i, R ≤ |pole i|) (hc : ∀ i, |weight i| ≤ 1)
    (n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ R / 2) :
    ‖jet linear pole weight n w‖ ≤
      (n.factorial : ℝ) * (max 1 (2 / R)) ^ (n + 1) * ((Fintype.card ι : ℝ) + |linear|) := by
  let D := max 1 (2 / R)
  have hD : 1 ≤ D := le_max_left _ _
  have hDn : 0 ≤ D := zero_le_one.trans hD
  have hpow : 1 ≤ D ^ (n + 1) := one_le_pow₀ hD
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hprod : 1 ≤ (n.factorial : ℝ) * D ^ (n + 1) := by nlinarith
  have hterm (i : ι) : ‖(weight i : ℂ) * ((pole i : ℂ) - w)⁻¹ ^ (n + 1)‖ ≤ D ^ (n + 1) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hi := (inverse_bound (pole i) R hR (hp i) w hw).trans (le_max_right 1 (2 / R))
    calc
      _ ≤ 1 * D ^ (n + 1) := mul_le_mul (hc i)
        (pow_le_pow_left₀ (norm_nonneg _) hi _) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hsum : ‖∑ i, (weight i : ℂ) * ((pole i : ℂ) - w)⁻¹ ^ (n + 1)‖ ≤
      (Fintype.card ι : ℝ) * D ^ (n + 1) := by
    calc
      _ ≤ ∑ i, ‖(weight i : ℂ) * ((pole i : ℂ) - w)⁻¹ ^ (n + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, D ^ (n + 1) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = _ := by simp
  have hlin : ‖if n = 0 then (linear : ℂ) else 0‖ ≤ |linear| := by
    split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_nonneg]
  calc
    _ ≤ ‖if n = 0 then (linear : ℂ) else 0‖ +
        ‖(n.factorial : ℂ) * ∑ i, (weight i : ℂ) * ((pole i : ℂ) - w)⁻¹ ^ (n + 1)‖ := norm_sub_le _ _
    _ ≤ |linear| + (n.factorial : ℝ) * ((Fintype.card ι : ℝ) * D ^ (n + 1)) := by
      rw [norm_mul, Complex.norm_natCast]
      exact add_le_add hlin (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ ≤ _ := by dsimp only [D] at *; nlinarith [abs_nonneg linear]

theorem jet_one_zero {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ) :
    jet linear pole weight 0 0 = ((linear - ∑ i, weight i / pole i : ℝ) : ℂ) := by
  simp [jet, Complex.ofReal_sub, Complex.ofReal_sum, div_eq_mul_inv]

theorem jet_two_zero {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ) :
    jet linear pole weight 1 0 = ((-∑ i, weight i / (pole i) ^ 2 : ℝ) : ℂ) := by
  simp [jet, Complex.ofReal_neg, Complex.ofReal_sum,
    Complex.ofReal_pow, div_eq_mul_inv, inv_pow]

/-- The explicit derivatives of a phase with real poles and weights are real
on the real axis, even when totalized at a pole. -/
theorem jet_ofReal {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ)
    (n : ℕ) (x : ℝ) :
    jet linear pole weight n (x : ℂ) =
      (((if n = 0 then linear else 0) - (n.factorial : ℝ) *
        ∑ i, weight i * (pole i - x)⁻¹ ^ (n + 1) : ℝ) : ℂ) := by
  simp only [jet, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast, apply_ite,
    Complex.ofReal_zero]

theorem jet_im_ofReal {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ)
    (n : ℕ) (x : ℝ) : (jet linear pole weight n (x : ℂ)).im = 0 := by
  rw [jet_ofReal]
  rfl

end LogPhase
