module

public import Bernoulli.Spatial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

/-!
The geometric update in Definition 1.2 of arXiv:2606.27261v1.
The one-step weights are defined without spectral or summability assumptions.
Time `t` is always absolute. Spatial bounds are separate theorem hypotheses.
-/
@[expose] public section
set_option autoImplicit false

open Filter
open scoped Topology

namespace Geometric

structure Environment where
  rate : ℕ → ℝ
  beta : ℕ → ℝ
  rate_pos : ∀ x, 0 < rate x
  beta_nonneg : ∀ t, 0 ≤ beta t

/-- Probability of passing a site during a geometric update. -/
noncomputable def jumpFactor (E : Environment) (t x : ℕ) : ℝ :=
  E.beta t * E.rate x / (1 + E.beta t * E.rate x)

/-- Probability of making at least `k` jumps from `y` at absolute time `t`. -/
noncomputable def tail (E : Environment) (t y k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, jumpFactor E t (y + i)

/-- Definition 1.2: probability of jumping from `y` to `y+k`. -/
noncomputable def jumpWeight (E : Environment) (t y k : ℕ) : ℝ :=
  tail E t y k / (1 + E.beta t * E.rate (y + k))

/-- The geometric kernel on arbitrary starting and ending sites. -/
noncomputable def step (E : Environment) (t y z : ℕ) : ℝ :=
  if y ≤ z then jumpWeight E t y (z - y) else 0

/-- The transformed factor used in the proof of Proposition 3.1. -/
noncomputable def spectralFactor (E : Environment) (t x : ℕ) (w : ℂ) : ℂ :=
  (E.beta t : ℂ) * ((E.rate x : ℂ) - w) / (1 + (E.beta t : ℂ) * E.rate x)

/-- The paper's finite product `A_k(w)`. -/
noncomputable def spectralTail (E : Environment) (t y k : ℕ) (w : ℂ) : ℂ :=
  ∏ i ∈ Finset.range k, spectralFactor E t (y + i) w

/-- The complex term being summed in the one-step expectation. -/
noncomputable def eigenTerm (E : Environment) (t y k : ℕ) (w : ℂ) : ℂ :=
  (jumpWeight E t y k : ℂ) * Inhomogeneous.rho E.rate (y + k) w

theorem denominator_pos (E : Environment) (t x : ℕ) : 0 < 1 + E.beta t * E.rate x := by
  have h := mul_nonneg (E.beta_nonneg t) (E.rate_pos x).le
  linarith

theorem denominator_ne_zero (E : Environment) (t x : ℕ) :
    (1 + (E.beta t : ℂ) * E.rate x) ≠ 0 := by
  exact_mod_cast (ne_of_gt (denominator_pos E t x))

theorem jumpFactor_nonneg (E : Environment) (t x : ℕ) : 0 ≤ jumpFactor E t x :=
  div_nonneg (mul_nonneg (E.beta_nonneg t) (E.rate_pos x).le) (denominator_pos E t x).le

@[simp] theorem tail_zero (E : Environment) (t y : ℕ) : tail E t y 0 = 1 := by
  simp [tail]

theorem tail_succ (E : Environment) (t y k : ℕ) :
    tail E t y (k + 1) = tail E t y k * jumpFactor E t (y + k) :=
  Finset.prod_range_succ _ _

@[simp] theorem spectralTail_zero (E : Environment) (t y : ℕ) (w : ℂ) :
    spectralTail E t y 0 w = 1 := by simp [spectralTail]

theorem spectralTail_succ (E : Environment) (t y k : ℕ) (w : ℂ) :
    spectralTail E t y (k + 1) w =
      spectralTail E t y k w * spectralFactor E t (y + k) w :=
  Finset.prod_range_succ _ _

theorem tail_nonneg (E : Environment) (t y k : ℕ) : 0 ≤ tail E t y k :=
  Finset.prod_nonneg (fun _ _ => jumpFactor_nonneg E t _)

theorem jumpWeight_nonneg (E : Environment) (t y k : ℕ) : 0 ≤ jumpWeight E t y k :=
  div_nonneg (tail_nonneg E t y k) (denominator_pos E t (y + k)).le

theorem step_nonneg (E : Environment) (t y z : ℕ) : 0 ≤ step E t y z := by
  unfold step
  split_ifs
  · exact jumpWeight_nonneg E t y _
  · exact le_refl 0

@[simp] theorem step_add (E : Environment) (t y k : ℕ) :
    step E t y (y + k) = jumpWeight E t y k := by simp [step]

theorem step_eq_zero_of_lt (E : Environment) (t y z : ℕ) (h : z < y) :
    step E t y z = 0 := by simp [step, Nat.not_le.mpr h]

/-- The polynomial recursion absorbs each geometric jump factor. -/
theorem jumpFactor_mul_rho_factor (E : Environment) (t x : ℕ) (w : ℂ) :
    (jumpFactor E t x : ℂ) * (1 - w / (E.rate x : ℂ)) = spectralFactor E t x w := by
  have hr : (E.rate x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (E.rate_pos x)
  simp only [jumpFactor, spectralFactor, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_one]
  field_simp

theorem tail_mul_rho (E : Environment) (t y k : ℕ) (w : ℂ) :
    (tail E t y k : ℂ) * Inhomogeneous.rho E.rate (y + k) w =
      Inhomogeneous.rho E.rate y w * spectralTail E t y k w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tail_succ, Complex.ofReal_mul, Nat.add_succ, Inhomogeneous.rho_succ,
      spectralTail_succ]
    calc
      _ = ((tail E t y k : ℂ) * Inhomogeneous.rho E.rate (y + k) w) *
          ((jumpFactor E t (y + k) : ℂ) * (1 - w / (E.rate (y + k) : ℂ))) := by ring
      _ = _ := by rw [ih, jumpFactor_mul_rho_factor]; ring

theorem eigenTerm_eq (E : Environment) (t y k : ℕ) (w : ℂ) :
    eigenTerm E t y k w = Inhomogeneous.rho E.rate y w * spectralTail E t y k w /
      (1 + (E.beta t : ℂ) * E.rate (y + k)) := by
  simp only [eigenTerm, jumpWeight, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_mul]
  rw [div_mul_eq_mul_div, tail_mul_rho]

/-- A finite telescoping formula; no convergence claim is used here. -/
theorem eigenTerm_partial_sum (E : Environment) (t y n : ℕ) (w : ℂ)
    (hw : 1 + (E.beta t : ℂ) * w ≠ 0) :
    (∑ k ∈ Finset.range n, eigenTerm E t y k w) =
      Inhomogeneous.rho E.rate y w / (1 + (E.beta t : ℂ) * w) *
        (1 - spectralTail E t y n w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, eigenTerm_eq, spectralTail_succ]
    unfold spectralFactor
    have hd := denominator_ne_zero E t (y + n)
    field_simp
    ring

/-- A uniform contraction gives the explicit geometric bound on the remainder. -/
theorem spectralTail_norm_le (E : Environment) (t y k : ℕ) (w : ℂ) (q : ℝ)
    (hq : 0 ≤ q) (hfactor : ∀ x, ‖spectralFactor E t x w‖ ≤ q) :
    ‖spectralTail E t y k w‖ ≤ q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [spectralTail_succ, norm_mul, pow_succ]
    exact mul_le_mul ih (hfactor _) (norm_nonneg _) (pow_nonneg hq _)

/-- The geometric comparison also controls the actual expectation terms. -/
theorem eigenTerm_norm_le (E : Environment) (t y k : ℕ) (w : ℂ) (q : ℝ)
    (hq : 0 ≤ q) (hfactor : ∀ x, ‖spectralFactor E t x w‖ ≤ q) :
    ‖eigenTerm E t y k w‖ ≤ ‖Inhomogeneous.rho E.rate y w‖ * q ^ k := by
  have hd : ‖1 + (E.beta t : ℂ) * E.rate (y + k)‖ =
      1 + E.beta t * E.rate (y + k) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (denominator_pos E t (y + k))]
  rw [eigenTerm_eq, norm_div, norm_mul, hd]
  calc
    _ ≤ ‖Inhomogeneous.rho E.rate y w‖ * ‖spectralTail E t y k w‖ := by
      apply div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have := mul_nonneg (E.beta_nonneg t) (E.rate_pos (y + k)).le
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (spectralTail_norm_le E t y k w q hq hfactor) (norm_nonneg _)

/-- Absolute convergence, proved before the infinite sum is evaluated. -/
theorem eigenTerm_summable_norm_of_contraction (E : Environment) (t y : ℕ) (w : ℂ)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (hfactor : ∀ x, ‖spectralFactor E t x w‖ ≤ q) :
    Summable (fun k => ‖eigenTerm E t y k w‖) := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => eigenTerm_norm_le E t y k w q hq hfactor)
    ((summable_geometric_of_lt_one hq hq1).mul_left ‖Inhomogeneous.rho E.rate y w‖)

/-- The telescoping remainder tends to zero, uniformly in the starting site. -/
theorem spectralTail_tendsto_zero (E : Environment) (t y : ℕ) (w : ℂ) (q : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hfactor : ∀ x, ‖spectralFactor E t x w‖ ≤ q) :
    Tendsto (fun k => spectralTail E t y k w) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun k => spectralTail_norm_le E t y k w q hq hfactor)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1)

/-- The convergent geometric one-step eigenfunction identity under a uniform
contraction hypothesis, which the paper's disk will imply below. -/
theorem eigenfunction_hasSum_of_contraction (E : Environment) (t y : ℕ) (w : ℂ)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (hfactor : ∀ x, ‖spectralFactor E t x w‖ ≤ q)
    (hw : 1 + (E.beta t : ℂ) * w ≠ 0) :
    HasSum (fun k => eigenTerm E t y k w)
      (Inhomogeneous.rho E.rate y w / (1 + (E.beta t : ℂ) * w)) := by
  apply (hasSum_iff_tendsto_nat_of_summable_norm
    (eigenTerm_summable_norm_of_contraction E t y w q hq hq1 hfactor)).mpr
  simp only [eigenTerm_partial_sum E t y _ w hw]
  simpa using (tendsto_const_nhds (x :=
    Inhomogeneous.rho E.rate y w / (1 + (E.beta t : ℂ) * w))).mul
    ((tendsto_const_nhds (x := (1 : ℂ))).sub
      (spectralTail_tendsto_zero E t y w q hq hq1 hfactor))

/-- A strict contraction also excludes the pole of the eigenvalue. -/
theorem eigenvalue_denominator_ne_zero (E : Environment) (t : ℕ) (w : ℂ) (q : ℝ)
    (hq : q < 1) (hfactor : ∀ x, ‖spectralFactor E t x w‖ ≤ q) :
    1 + (E.beta t : ℂ) * w ≠ 0 := by
  intro hw
  have hf : spectralFactor E t 0 w = 1 := by
    unfold spectralFactor
    apply (div_eq_iff (denominator_ne_zero E t 0)).mpr
    linear_combination -hw
  have h := hfactor 0
  rw [hf, norm_one] at h
  linarith

/-- Explicit uniform contraction from spatial bounds and a spectral margin.
This avoids selecting a maximum over a compact interval. -/
theorem exists_spectral_contraction (E : Environment) (t : ℕ) (w : ℂ) (L M : ℝ)
    (hL : ∀ x, L ≤ E.rate x) (hM : ∀ x, E.rate x ≤ M)
    (hgap : E.beta t * (‖w - (L : ℂ)‖ - L) < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x, ‖spectralFactor E t x w‖ ≤ q := by
  let d := ‖w - (L : ℂ)‖
  have hd : 0 ≤ d := norm_nonneg _
  have hb := E.beta_nonneg t
  have hLM : L ≤ M := (hL 0).trans (hM 0)
  have hMp : 0 < M := (E.rate_pos 0).trans_le (hM 0)
  have hdenM : 0 < 1 + E.beta t * M := by positivity
  let q := E.beta t * (M - L + d) / (1 + E.beta t * M)
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hb (by linarith)) hdenM.le
  have hq1 : q < 1 := by
    apply (div_lt_one hdenM).mpr
    dsimp [d] at *
    nlinarith
  refine ⟨q, hq0, hq1, ?_⟩
  intro x
  have hrateL := hL x
  have hrateM := hM x
  have hnorm : ‖(E.rate x : ℂ) - w‖ ≤ E.rate x - L + d := by
    calc
      _ = ‖((E.rate x - L : ℝ) : ℂ) - (w - (L : ℂ))‖ := by
        congr 1
        push_cast
        ring
      _ ≤ ‖((E.rate x - L : ℝ) : ℂ)‖ + ‖w - (L : ℂ)‖ := norm_sub_le _ _
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrateL)]
  have hden : ‖1 + (E.beta t : ℂ) * E.rate x‖ = 1 + E.beta t * E.rate x := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (denominator_pos E t x)]
  rw [spectralFactor, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hb, hden]
  calc
    _ ≤ E.beta t * (E.rate x - L + d) / (1 + E.beta t * E.rate x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hb)
        (denominator_pos E t x).le
    _ ≤ q := by
      apply (div_le_div_iff₀ (denominator_pos E t x) hdenM).mpr
      have h := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hrateM))
        (sub_nonneg.mpr hgap.le)
      change E.beta t * (d - L) < 1 at hgap
      nlinarith only [h]

/-- The disk in Proposition 3.1 gives the required strict spectral margin.
The non-strict temporal bound even allows the zero-parameter update. -/
theorem spectral_margin_of_disk (E : Environment) (t : ℕ) (w : ℂ) (L U : ℝ)
    (hU : 0 < U) (hbeta : E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    E.beta t * (‖w - (L : ℂ)‖ - L) < 1 := by
  have ha : ‖w - (L : ℂ)‖ - L < U⁻¹ := by linarith
  by_cases hn : ‖w - (L : ℂ)‖ - L ≤ 0
  · have h := mul_nonpos_of_nonneg_of_nonpos (E.beta_nonneg t) hn
    linarith
  · have hp : 0 < ‖w - (L : ℂ)‖ - L := lt_of_not_ge hn
    calc
      _ ≤ U * (‖w - (L : ℂ)‖ - L) := mul_le_mul_of_nonneg_right hbeta hp.le
      _ < U * U⁻¹ := mul_lt_mul_of_pos_left ha hU
      _ = 1 := mul_inv_cancel₀ hU.ne'

/-- The geometric one-step eigenfunction series on the disk stated in Proposition 3.1. -/
theorem eigenfunction_hasSum (E : Environment) (t y : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ x, L ≤ E.rate x) (hM : ∀ x, E.rate x ≤ M)
    (hbeta : E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    HasSum (fun k => eigenTerm E t y k w)
      (Inhomogeneous.rho E.rate y w / (1 + (E.beta t : ℂ) * w)) := by
  obtain ⟨q, hq0, hq1, hfactor⟩ := exists_spectral_contraction E t w L M hL hM
    (spectral_margin_of_disk E t w L U hU hbeta hw)
  exact eigenfunction_hasSum_of_contraction E t y w q hq0 hq1 hfactor
    (eigenvalue_denominator_ne_zero E t w q hq1 hfactor)

/-- Absolute convergence of the series in the geometric eigenfunction identity. -/
theorem eigenfunction_summable_norm (E : Environment) (t y : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ x, L ≤ E.rate x) (hM : ∀ x, E.rate x ≤ M)
    (hbeta : E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    Summable (fun k => ‖eigenTerm E t y k w‖) := by
  obtain ⟨q, hq0, hq1, hfactor⟩ := exists_spectral_contraction E t w L M hL hM
    (spectral_margin_of_disk E t w L U hU hbeta hw)
  exact eigenTerm_summable_norm_of_contraction E t y w q hq0 hq1 hfactor

/-- Proposition 3.1's geometric one-step identity, as an evaluated infinite sum. -/
theorem one_step_eigenfunction (E : Environment) (t y : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ x, L ≤ E.rate x) (hM : ∀ x, E.rate x ≤ M)
    (hbeta : E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    (∑' k, (jumpWeight E t y k : ℂ) * Inhomogeneous.rho E.rate (y + k) w) =
      Inhomogeneous.rho E.rate y w / (1 + (E.beta t : ℂ) * w) :=
  (eigenfunction_hasSum E t y w L M U hU hL hM hbeta hw).tsum_eq

/-- Non-defectiveness under bounded spatial rates. No positive lower bound is needed. -/
theorem jumpWeight_hasSum (E : Environment) (t y : ℕ) (M : ℝ)
    (hM : ∀ x, E.rate x ≤ M) : HasSum (fun k => jumpWeight E t y k) 1 := by
  obtain ⟨q, hq0, hq1, hfactor⟩ := exists_spectral_contraction E t 0 0 M
    (fun x => (E.rate_pos x).le) hM (by simp)
  have h := eigenfunction_hasSum_of_contraction E t y 0 q hq0 hq1 hfactor (by simp)
  have hcomplex : HasSum (fun k => (jumpWeight E t y k : ℂ)) 1 := by
    simpa [eigenTerm, Inhomogeneous.rho] using h
  simpa using Complex.hasSum_re hcomplex

theorem jumpWeight_total (E : Environment) (t y : ℕ) (M : ℝ)
    (hM : ∀ x, E.rate x ≤ M) : ∑' k, jumpWeight E t y k = 1 :=
  (jumpWeight_hasSum E t y M hM).tsum_eq

/-- The total geometric weight is also one when indexed by terminal site. -/
theorem step_hasSum (E : Environment) (t y : ℕ) (M : ℝ)
    (hM : ∀ x, E.rate x ≤ M) : HasSum (fun z => step E t y z) 1 := by
  have hz : ∑ z ∈ Finset.range y, step E t y z = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    exact step_eq_zero_of_lt E t y z (Finset.mem_range.mp hz)
  have h : HasSum (fun k => step E t y (k + y)) 1 := by
    simpa [Nat.add_comm] using jumpWeight_hasSum E t y M hM
  simpa [hz] using (hasSum_nat_add_iff y).mp h

theorem step_total (E : Environment) (t y : ℕ) (M : ℝ)
    (hM : ∀ x, E.rate x ≤ M) : ∑' z, step E t y z = 1 :=
  (step_hasSum E t y M hM).tsum_eq

/-- Absolute convergence also holds when the sum is indexed by the terminal site. -/
theorem step_eigenfunction_summable_norm (E : Environment) (t y : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ x, L ≤ E.rate x) (hM : ∀ x, E.rate x ≤ M)
    (hbeta : E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    Summable (fun z => ‖(step E t y z : ℂ) * Inhomogeneous.rho E.rate z w‖) := by
  have h : Summable (fun k =>
      ‖(step E t y (k + y) : ℂ) * Inhomogeneous.rho E.rate (k + y) w‖) := by
    simpa [eigenTerm, Nat.add_comm] using
      eigenfunction_summable_norm E t y w L M U hU hL hM hbeta hw
  exact (summable_nat_add_iff y).mp h

/-- The convergent eigenfunction identity for the geometric kernel on all of `ℕ`. -/
theorem step_eigenfunction_hasSum (E : Environment) (t y : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ x, L ≤ E.rate x) (hM : ∀ x, E.rate x ≤ M)
    (hbeta : E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    HasSum (fun z => (step E t y z : ℂ) * Inhomogeneous.rho E.rate z w)
      (Inhomogeneous.rho E.rate y w / (1 + (E.beta t : ℂ) * w)) := by
  have hz : ∑ z ∈ Finset.range y,
      (step E t y z : ℂ) * Inhomogeneous.rho E.rate z w = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    simp [step_eq_zero_of_lt E t y z (Finset.mem_range.mp hz)]
  have h : HasSum (fun k =>
      (step E t y (k + y) : ℂ) * Inhomogeneous.rho E.rate (k + y) w)
      (Inhomogeneous.rho E.rate y w / (1 + (E.beta t : ℂ) * w)) := by
    simpa [eigenTerm, Nat.add_comm] using
      eigenfunction_hasSum E t y w L M U hU hL hM hbeta hw
  simpa only [hz, add_zero] using
    (hasSum_nat_add_iff (f := fun z =>
      (step E t y z : ℂ) * Inhomogeneous.rho E.rate z w) y).mp h

/-- The zero temporal parameter is the identity update, as allowed in Definition 1.2. -/
theorem jumpWeight_beta_zero (E : Environment) (t y k : ℕ) (hbeta : E.beta t = 0) :
    jumpWeight E t y k = if k = 0 then 1 else 0 := by
  cases k <;> simp [jumpWeight, tail, jumpFactor, hbeta]

/-- The formula in Definition 1.2, including the empty jump product. -/
theorem step_source_formula (E : Environment) (t y k : ℕ) :
    step E t y (y + k) = (1 + E.beta t * E.rate (y + k))⁻¹ *
      ∏ i ∈ Finset.range k,
        (E.beta t * E.rate (y + i) / (1 + E.beta t * E.rate (y + i))) := by
  rw [step_add]
  simp only [jumpWeight, tail, jumpFactor, div_eq_mul_inv, mul_comm]

end Geometric
