module
public import Bernoulli.CollisionConstant
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.Vandermonde

/-! Exact Gamma moment determinants for the Gaussian ordered integral.
Factoring Gamma row weights leaves evaluations of monic Pochhammer polynomials. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Polynomial
namespace GaussianVandermonde

theorem gamma_add_nat (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Real.Gamma (a + k) = Real.Gamma a * (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1 : ℕ) = (a + k) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity : a + (k : ℝ) ≠ 0), ih, ascPochhammer_succ_eval]
    ring

theorem det_vandermonde_nat (m : ℕ) :
    (Matrix.vandermonde (fun i : Fin m => (i.val : ℝ))).det =
      ∏ i : Fin m, (i.val.factorial : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial,
      Fin.prod_univ_eq_prod_range (fun i => (i.factorial : ℝ))]
    exact_mod_cast (Nat.prod_range_succ_factorial m).symm

theorem gamma_hankel_det (m : ℕ) (a : ℝ) (ha : 0 < a) :
    (Matrix.of fun i j : Fin m => Real.Gamma (a + i.val + j.val)).det =
      (∏ i : Fin m, Real.Gamma (a + i.val)) * ∏ i : Fin m, (i.val.factorial : ℝ) := by
  have he : (Matrix.of fun i j : Fin m => Real.Gamma (a + i.val + j.val)) =
      Matrix.of (fun i j : Fin m => Real.Gamma (a + i.val) *
        (ascPochhammer ℝ j.val).eval ((i.val : ℝ) + a)) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, gamma_add_nat (a + i.val) (by positivity) j.val]
    rw [add_comm a (i.val : ℝ)]
  rw [he, Matrix.det_mul_column]
  have hv := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i : Fin m => (i.val : ℝ) + a) (fun j : Fin m => ascPochhammer ℝ j.val)
    (fun _ => ascPochhammer_natDegree ℝ _) (fun _ => monic_ascPochhammer ℝ _)
  congr 1
  calc
    _ = (Matrix.vandermonde (fun i : Fin m => (i.val : ℝ) + a)).det := by
      convert! hv.symm using 1
    _ = _ := by rw [Matrix.det_vandermonde_add, det_vandermonde_nat]

noncomputable def gaussianPairMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => 2 * Real.Gamma ((i.val : ℝ) + j.val + 1 / 2)

theorem gaussianPairMatrix_det (m : ℕ) :
    (gaussianPairMatrix m).det = (2 : ℝ) ^ m *
      ((∏ i : Fin m, Real.Gamma ((i.val : ℝ) + 1 / 2)) *
        ∏ i : Fin m, (i.val.factorial : ℝ)) := by
  have he : gaussianPairMatrix m = Matrix.of (fun i j : Fin m => (2 : ℝ) *
      (Matrix.of fun i j : Fin m => Real.Gamma (1 / 2 + i.val + j.val)) i j) := by
    ext i j
    simp only [gaussianPairMatrix, Matrix.of_apply]
    congr 2
    ring
  rw [he, Matrix.det_mul_column, gamma_hankel_det m (1 / 2) (by norm_num)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  rw [add_comm]

end GaussianVandermonde
