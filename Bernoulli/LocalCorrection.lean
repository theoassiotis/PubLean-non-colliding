module

public import Bernoulli.LogPhase
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.ENat.Basic
public import Mathlib.Tactic

/-! The odd-order selection (100) and the exact polynomial correction of
Proposition 2.8, including the infinite-order case. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Set
open scoped Topology ContDiff

namespace LocalDescent

def OddNonzero (f : ℂ → ℂ) (u : ℂ) (n : ℕ) : Prop :=
  iteratedDeriv (2 * n + 1) f u ≠ 0

noncomputable def oddOrder (f : ℂ → ℂ) (u : ℂ) : ℕ∞ :=
  if h : ∃ n, OddNonzero f u n then (Nat.find h : ℕ∞) else ⊤

noncomputable def coefficient (f : ℂ → ℂ) (u : ℂ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) / (2 * n + 1 : ℕ) *
    (iteratedDeriv (2 * n + 1) f u).re / (iteratedDeriv 2 f u).re

noncomputable def correction (f : ℂ → ℂ) (u : ℂ) (θ : ℝ) : ℝ :=
  if h : ∃ n, OddNonzero f u n then
    coefficient f u (Nat.find h) / ((2 * Nat.find h).factorial : ℝ) * θ ^ (2 * Nat.find h)
  else 0

noncomputable def correctionSlope (f : ℂ → ℂ) (u : ℂ) (θ : ℝ) : ℝ :=
  if h : ∃ n, OddNonzero f u n then
    (2 * Nat.find h : ℕ) * (coefficient f u (Nat.find h) /
      ((2 * Nat.find h).factorial : ℝ)) * θ ^ (2 * Nat.find h - 1)
  else 0

noncomputable def curve (f : ℂ → ℂ) (u : ℝ) (θ : ℝ) : ℂ :=
  (u : ℂ) + I * (θ : ℂ) + (correction f (u : ℂ) θ : ℂ)

noncomputable def velocity (f : ℂ → ℂ) (u : ℝ) (θ : ℝ) : ℂ :=
  I + (correctionSlope f (u : ℂ) θ : ℂ)

theorem oddOrder_finite {f : ℂ → ℂ} {u : ℂ} (h : ∃ n, OddNonzero f u n) :
    oddOrder f u = (Nat.find h : ℕ∞) := by simp only [oddOrder, dite_eq_left h]

theorem oddOrder_infinite {f : ℂ → ℂ} {u : ℂ} (h : ¬∃ n, OddNonzero f u n) :
    oddOrder f u = ⊤ ∧ (∀ n, iteratedDeriv (2 * n + 1) f u = 0) ∧ correction f u = 0 := by
  refine ⟨by simp only [oddOrder, dite_eq_right h], ?_, ?_⟩
  · simpa only [not_exists, OddNonzero, not_not] using h
  · funext θ
    simp only [correction, dite_eq_right h, Pi.zero_apply]

theorem oddOrder_minimal {f : ℂ → ℂ} {u : ℂ} (h : ∃ n, OddNonzero f u n) :
    OddNonzero f u (Nat.find h) ∧ ∀ k < Nat.find h, ¬OddNonzero f u k :=
  ⟨Nat.find_spec h, fun _ hk => Nat.find_min h hk⟩

theorem oddOrder_pos {f : ℂ → ℂ} {u : ℂ} (hcrit : iteratedDeriv 1 f u = 0)
    (h : ∃ n, OddNonzero f u n) : 1 ≤ Nat.find h := by
  have hn := Nat.find_spec h
  by_contra hle
  have heq : Nat.find h = 0 := by omega
  simp only [OddNonzero, heq, mul_zero, zero_add, hcrit, ne_eq, not_true_eq_false] at hn

theorem coefficient_complex (f : ℂ → ℂ) (u : ℂ) (n : ℕ)
    (hodd : (iteratedDeriv (2 * n + 1) f u).im = 0)
    (htwo : (iteratedDeriv 2 f u).im = 0) :
    (coefficient f u n : ℂ) = (-1 : ℂ) ^ (n + 1) / (2 * n + 1 : ℕ) *
      iteratedDeriv (2 * n + 1) f u / iteratedDeriv 2 f u := by
  have ho : ((iteratedDeriv (2 * n + 1) f u).re : ℂ) = iteratedDeriv (2 * n + 1) f u := by
    apply Complex.ext <;> simp [hodd]
  have ht : ((iteratedDeriv 2 f u).re : ℂ) = iteratedDeriv 2 f u := by
    apply Complex.ext <;> simp [htwo]
  simp only [coefficient, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast, ho, ht]

/-- The finite branch in the paper, expressed using the independent odd order. -/
theorem correction_of_order (f : ℂ → ℂ) (u : ℂ) (n : ℕ)
    (horder : oddOrder f u = (n : ℕ∞)) (θ : ℝ) :
    correction f u θ = coefficient f u n / ((2 * n).factorial : ℝ) * θ ^ (2 * n) := by
  by_cases h : ∃ k, OddNonzero f u k
  · have heq : Nat.find h = n := by
      have heq := horder
      rw [oddOrder_finite h] at heq
      exact_mod_cast heq
    simp only [correction, dite_eq_left h, heq]
  · rw [(oddOrder_infinite h).1] at horder
    exact (ENat.natCast_ne_top n horder.symm).elim

theorem correction_of_infinite_order (f : ℂ → ℂ) (u : ℂ)
    (horder : oddOrder f u = ⊤) : correction f u = 0 := by
  by_cases h : ∃ k, OddNonzero f u k
  · rw [oddOrder_finite h] at horder
    exact (ENat.natCast_ne_top _ horder).elim
  · exact (oddOrder_infinite h).2.2

theorem curve_of_order (f : ℂ → ℂ) (u : ℝ) (n : ℕ)
    (horder : oddOrder f (u : ℂ) = (n : ℕ∞)) (θ : ℝ) :
    curve f u θ = (u : ℂ) + I * (θ : ℂ) +
      (coefficient f (u : ℂ) n : ℂ) / ((2 * n).factorial : ℂ) * (θ : ℂ) ^ (2 * n) := by
  simp only [curve, correction_of_order f (u : ℂ) n horder θ, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow]

theorem curve_of_infinite_order (f : ℂ → ℂ) (u : ℝ)
    (horder : oddOrder f (u : ℂ) = ⊤) (θ : ℝ) :
    curve f u θ = (u : ℂ) + I * (θ : ℂ) := by
  simp only [curve, correction_of_infinite_order f (u : ℂ) horder,
    Pi.zero_apply, Complex.ofReal_zero, add_zero]

theorem correction_hasDerivAt (f : ℂ → ℂ) (u : ℂ) (θ : ℝ) :
    HasDerivAt (correction f u) (correctionSlope f u θ) θ := by
  change HasDerivAt (fun x => correction f u x) (correctionSlope f u θ) θ
  by_cases h : ∃ n, OddNonzero f u n
  · simpa only [correction, correctionSlope, dite_eq_left h, Pi.pow_apply, id_eq,
      mul_one, mul_assoc, mul_left_comm, mul_comm] using
      ((hasDerivAt_id θ).fun_pow (2 * Nat.find h)).const_mul
        (coefficient f u (Nat.find h) / ((2 * Nat.find h).factorial : ℝ))
  · simpa only [correction, correctionSlope, dite_eq_right h] using hasDerivAt_const θ (0 : ℝ)

theorem correction_contDiff (f : ℂ → ℂ) (u : ℂ) : ContDiff ℝ ∞ (correction f u) := by
  change ContDiff ℝ ∞ (fun θ => correction f u θ)
  by_cases h : ∃ n, OddNonzero f u n
  · simp only [correction, dite_eq_left h]
    fun_prop
  · simp only [correction, dite_eq_right h]
    fun_prop

theorem curve_contDiff (f : ℂ → ℂ) (u : ℝ) : ContDiff ℝ ∞ (curve f u) := by
  unfold curve
  exact (contDiff_const.add (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp contDiff_id))).add
    (Complex.ofRealCLM.contDiff.comp (correction_contDiff f (u : ℂ)))

theorem curve_hasDerivAt (f : ℂ → ℂ) (u θ : ℝ) :
    HasDerivAt (curve f u) (velocity f u θ) θ := by
  convert! (((hasDerivAt_id θ).ofReal_comp.const_mul I).const_add (u : ℂ)).add
    (correction_hasDerivAt f (u : ℂ) θ).ofReal_comp using 1
  simp [velocity]

@[simp] theorem curve_im (f : ℂ → ℂ) (u θ : ℝ) : (curve f u θ).im = θ := by
  simp [curve]

theorem curve_injective (f : ℂ → ℂ) (u : ℝ) : Function.Injective (curve f u) := by
  intro x y h
  simpa only [curve_im] using congrArg Complex.im h

theorem correction_zero (f : ℂ → ℂ) (u : ℂ) (hcrit : iteratedDeriv 1 f u = 0) :
    correction f u 0 = 0 := by
  by_cases h : ∃ n, OddNonzero f u n
  · have hn := oddOrder_pos hcrit h
    simp only [correction, dite_eq_left h, zero_pow (by omega : 2 * Nat.find h ≠ 0), mul_zero]
  · simp only [correction, dite_eq_right h]

theorem curve_zero (f : ℂ → ℂ) (u : ℝ) (hcrit : iteratedDeriv 1 f (u : ℂ) = 0) :
    curve f u 0 = (u : ℂ) := by simp [curve, correction_zero f _ hcrit]

end LocalDescent
