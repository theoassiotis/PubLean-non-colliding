module
public import Bernoulli.CharacteristicPolynomial
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The exact finite Taylor expansion of rho_x, on all of the complex plane. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Polynomial Complex
namespace Inhomogeneous

theorem rhoPolynomial_natDegree_le (rate : ℕ → ℝ) (x : ℕ) : (rhoPolynomial rate x).natDegree ≤ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [rhoPolynomial_succ]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact ih.trans (Nat.le_succ x)
    · have h₁ := Polynomial.natDegree_mul_le (p := C ((rate x : ℂ)⁻¹)) (q := X * rhoPolynomial rate x)
      have h₂ := Polynomial.natDegree_mul_le (p := (X : ℂ[X])) (q := rhoPolynomial rate x)
      simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add] at h₁ h₂
      omega

theorem polynomial_taylor_coeff (p : ℂ[X]) (u : ℂ) (n : ℕ) :
    (p.taylor u).coeff n = iteratedDeriv n (fun z => p.eval z) u / (n.factorial : ℂ) := by
  rw [Polynomial.taylor_coeff, polynomial_iteratedDeriv]
  apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero n)).mpr
  have h := congrArg (fun q : ℂ[X] => q.eval u)
    (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) n) p)
  change (n.factorial • Polynomial.hasseDeriv n p).eval u = _ at h
  rw [Polynomial.eval_smul] at h
  simpa only [nsmul_eq_mul, mul_comm] using h

theorem rho_taylor (rate : ℕ → ℝ) (x : ℕ) (u w : ℂ) :
    rho rate x w = ∑ n ∈ Finset.range (x + 1),
      iteratedDeriv n (rho rate x) u / (n.factorial : ℂ) * (w - u) ^ n := by
  let p := rhoPolynomial rate x
  have heq : (fun z => p.eval z) = rho rate x := funext (rhoPolynomial_eval rate x)
  rw [← rhoPolynomial_eval rate x w, ← Polynomial.taylor_eval_sub u p w]
  rw [Polynomial.eval_eq_sum_range' (n := x + 1)]
  · apply Finset.sum_congr rfl
    intro n _
    rw [polynomial_taylor_coeff, heq]
  · rw [Polynomial.natDegree_taylor]
    exact Nat.lt_succ_of_le (rhoPolynomial_natDegree_le rate x)

end Inhomogeneous
