module

public import Bernoulli.Spatial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-! Polynomial coefficients and the derivative definition of h_N (Definition 1.10). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial

namespace Inhomogeneous

/-- The polynomial with positive elementary-symmetric coefficients. -/
noncomputable def positivePolynomial (rate : ℕ → ℝ) (x : ℕ) : ℝ[X] :=
  ∏ k ∈ Finset.range x, (1 + C (rate k)⁻¹ * X)

noncomputable def rhoPolynomial (rate : ℕ → ℝ) (x : ℕ) : ℂ[X] :=
  ∏ k ∈ Finset.range x, (1 - C ((rate k : ℂ)⁻¹) * X)

@[simp] theorem positivePolynomial_zero (rate : ℕ → ℝ) : positivePolynomial rate 0 = 1 := by
  simp [positivePolynomial]

@[simp] theorem rhoPolynomial_zero (rate : ℕ → ℝ) : rhoPolynomial rate 0 = 1 := by
  simp [rhoPolynomial]

theorem positivePolynomial_succ (rate : ℕ → ℝ) (x : ℕ) :
    positivePolynomial rate (x + 1) = positivePolynomial rate x +
      C (rate x)⁻¹ * (X * positivePolynomial rate x) := by
  rw [positivePolynomial, Finset.prod_range_succ]
  change positivePolynomial rate x * _ = _
  ring

theorem rhoPolynomial_succ (rate : ℕ → ℝ) (x : ℕ) :
    rhoPolynomial rate (x + 1) = rhoPolynomial rate x -
      C ((rate x : ℂ)⁻¹) * (X * rhoPolynomial rate x) := by
  rw [rhoPolynomial, Finset.prod_range_succ]
  change rhoPolynomial rate x * _ = _
  ring

/-- Exact agreement with equation (9), on all of the complex plane. -/
theorem rhoPolynomial_eval (rate : ℕ → ℝ) (x : ℕ) (w : ℂ) :
    (rhoPolynomial rate x).eval w = rho rate x w := by
  simp only [rhoPolynomial, rho, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X,
    div_eq_mul_inv, mul_comm w]

@[simp] theorem positivePolynomial_coeff_zero (rate : ℕ → ℝ) (x : ℕ) :
    (positivePolynomial rate x).coeff 0 = 1 := by
  induction x with
  | zero => simp
  | succ x ih => simp [positivePolynomial_succ, ih]

@[simp] theorem rhoPolynomial_coeff_zero (rate : ℕ → ℝ) (x : ℕ) :
    (rhoPolynomial rate x).coeff 0 = 1 := by
  induction x with
  | zero => simp
  | succ x ih => simp [rhoPolynomial_succ, ih]

/-- Elementary-symmetric coefficient recurrence, used by the positivity proof. -/
theorem positivePolynomial_coeff_succ (rate : ℕ → ℝ) (x j : ℕ) :
    (positivePolynomial rate (x + 1)).coeff (j + 1) =
      (positivePolynomial rate x).coeff (j + 1) + (rate x)⁻¹ * (positivePolynomial rate x).coeff j := by
  rw [positivePolynomial_succ, coeff_add, coeff_C_mul, coeff_X_mul]

theorem rhoPolynomial_coeff_succ (rate : ℕ → ℝ) (x j : ℕ) :
    (rhoPolynomial rate (x + 1)).coeff (j + 1) =
      (rhoPolynomial rate x).coeff (j + 1) - (rate x : ℂ)⁻¹ * (rhoPolynomial rate x).coeff j := by
  rw [rhoPolynomial_succ, coeff_sub, coeff_C_mul, coeff_X_mul]

theorem rhoPolynomial_coeff (rate : ℕ → ℝ) (x j : ℕ) :
    (rhoPolynomial rate x).coeff j = (-1 : ℂ) ^ j * ((positivePolynomial rate x).coeff j : ℂ) := by
  induction x generalizing j with
  | zero =>
    cases j <;> simp [coeff_one]
  | succ x ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [rhoPolynomial_coeff_succ, positivePolynomial_coeff_succ, ih, ih, pow_succ]
      push_cast
      ring

theorem polynomial_iteratedDeriv (p : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun w => p.eval w) = fun w => (Polynomial.derivative^[n] p).eval w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    rw [Polynomial.deriv, Function.iterate_succ_apply']

theorem rho_iteratedDeriv_zero (rate : ℕ → ℝ) (x j : ℕ) :
    iteratedDeriv j (fun w => rho rate x w) 0 =
      (j.factorial : ℂ) * (-1 : ℂ) ^ j * ((positivePolynomial rate x).coeff j : ℂ) := by
  have he : (fun w => rho rate x w) = fun w => (rhoPolynomial rate x).eval w :=
    funext (fun w => (rhoPolynomial_eval rate x w).symm)
  rw [he, polynomial_iteratedDeriv]
  change (Polynomial.derivative^[j] (rhoPolynomial rate x)).eval 0 = _
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul, rhoPolynomial_coeff, mul_assoc]

/-- Definition 1.10 in coefficient form; no differentiability obligations enter
the finite-dimensional determinant algebra. -/
noncomputable def h {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ) : ℝ :=
  (Matrix.of fun i j => (positivePolynomial rate (x i)).coeff j.val).det

/-- Exact equality with the paper's complex derivative determinant. -/
theorem h_eq_derivative_determinant {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ) :
    (h rate x : ℂ) = (Matrix.of fun i j => (-1 : ℂ) ^ j.val *
      iteratedDeriv j.val (fun w => rho rate (x i) w) 0 / (j.val.factorial : ℂ)).det := by
  rw [h]
  change Complex.ofRealHom (Matrix.of fun i j => (positivePolynomial rate (x i)).coeff j.val).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change ((positivePolynomial rate (x i)).coeff j.val : ℂ) = _
  simp only [Matrix.of_apply, rho_iteratedDeriv_zero]
  have hj : (j.val.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero j.val)
  have hs : (-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val = 1 := by
    rw [← mul_pow]
    simp
  field_simp
  linear_combination -((positivePolynomial rate (x i)).coeff j.val : ℂ) * hs

end Inhomogeneous
