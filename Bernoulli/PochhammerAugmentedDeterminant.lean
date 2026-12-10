module
public import Bernoulli.GaussianHankelDeterminant
public import Mathlib.LinearAlgebra.Matrix.Block

/-! The odd-dimensional moment determinant. Successive row differences
lower the Pochhammer degrees and preserve the last column 2^i. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Polynomial
namespace GaussianVandermonde

noncomputable def differenceMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.cases (if j = 0 then 1 else 0)
    (fun k => (if j = k.succ then 1 else 0) - (if j = k.castSucc then 1 else 0)) i

theorem differenceMatrix_mul_zero (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) :
    (differenceMatrix n * M) 0 j = M 0 j := by
  simp [Matrix.mul_apply, differenceMatrix]

theorem differenceMatrix_mul_succ (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin n) (j : Fin (n + 1)) :
    (differenceMatrix n * M) i.succ j = M i.succ j - M i.castSucc j := by
  simp [Matrix.mul_apply, differenceMatrix, sub_mul, Finset.sum_sub_distrib]

theorem differenceMatrix_diag (n : ℕ) (i : Fin (n + 1)) : differenceMatrix n i i = 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [differenceMatrix]
  · simp [differenceMatrix, (Fin.castSucc_lt_succ (i := j)).ne']

theorem differenceMatrix_det (n : ℕ) : (differenceMatrix n).det = 1 := by
  have htri : (differenceMatrix n).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    revert j
    refine Fin.cases ?_ (fun k => ?_) i
    · intro j hij
      simp [differenceMatrix, (ne_of_gt hij)]
    · intro j hij
      have h1 : j ≠ k.succ := ne_of_gt hij
      have h2 : j ≠ k.castSucc := by
        intro h
        subst j
        exact (Fin.castSucc_lt_succ (i := k)).not_gt hij
      simp [differenceMatrix, h1, h2]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp [differenceMatrix_diag]

noncomputable def augmentedPochhammer (m : ℕ) (a : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases ((2 : ℝ) ^ i.val)
    (fun k => (ascPochhammer ℝ k.val).eval (a + i.val)) j

theorem augmentedPochhammer_cast (m : ℕ) (a : ℝ) (i : Fin (m + 1)) (j : Fin m) :
    augmentedPochhammer m a i j.castSucc = (ascPochhammer ℝ j.val).eval (a + i.val) := by
  simp [augmentedPochhammer]

theorem augmentedPochhammer_last (m : ℕ) (a : ℝ) (i : Fin (m + 1)) :
    augmentedPochhammer m a i (Fin.last m) = (2 : ℝ) ^ i.val := by simp [augmentedPochhammer]

theorem augmentedPochhammer_zero (m : ℕ) (a : ℝ) (i : Fin (m + 1 + 1)) :
    augmentedPochhammer (m + 1) a i 0 = 1 := by
  have hh := augmentedPochhammer_cast (m + 1) a i (0 : Fin (m + 1))
  simpa only [Fin.castSucc_zero, Fin.val_zero, ascPochhammer_zero, eval_one] using hh

theorem pochhammer_eval_difference (j : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (j + 1)).eval (a + 1) - (ascPochhammer ℝ (j + 1)).eval a =
      ((j + 1 : ℕ) : ℝ) * (ascPochhammer ℝ j).eval (a + 1) := by
  have hh := congrArg (Polynomial.eval a) (ascPochhammer_succ_comp_X_add_one ℝ j)
  simp only [eval_comp, eval_add, eval_X, eval_one, eval_smul] at hh
  simp only [nsmul_eq_mul] at hh
  push_cast
  push_cast at hh
  linarith

theorem augmentedPochhammer_det_succ (m : ℕ) (a : ℝ) :
    (augmentedPochhammer (m + 1) a).det = (m.factorial : ℝ) * (augmentedPochhammer m (a + 1)).det := by
  let M := augmentedPochhammer (m + 1) a
  let D := differenceMatrix (m + 1) * M
  have hD : D.det = M.det := by rw [Matrix.det_mul, differenceMatrix_det, one_mul]
  have hcol0 : ∀ i : Fin (m + 1 + 1), D i 0 = if i = 0 then 1 else 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp only [D, M]
      rw [differenceMatrix_mul_zero]
      simp only [augmentedPochhammer_zero, ite_true]
    · dsimp only [D, M]
      rw [differenceMatrix_mul_succ]
      simp only [augmentedPochhammer_zero, sub_self, Fin.succ_ne_zero, ite_false]
  have hminor : D.submatrix Fin.succ Fin.succ = Matrix.of (fun i j : Fin (m + 1) =>
      (Fin.lastCases (1 : ℝ) (fun k : Fin m => ((k.val + 1 : ℕ) : ℝ)) j) *
        augmentedPochhammer m (a + 1) i j) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    dsimp only [D, M]
    rw [differenceMatrix_mul_succ]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.succ_last, augmentedPochhammer_last, Fin.lastCases_last, one_mul,
        Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring
    · have hk : k.castSucc.succ = k.succ.castSucc := rfl
      rw [hk, augmentedPochhammer_cast, augmentedPochhammer_cast,
        Fin.lastCases_castSucc, augmentedPochhammer_cast]
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [show a + ((i.val + 1 : ℕ) : ℝ) = (a + i.val) + 1 by push_cast; ring,
        pochhammer_eval_difference]
      congr 2
      ring
  have hexpand : D.det = (D.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [hcol0, ite_true, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
      Fin.succ_ne_zero, ite_false, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← hD, hexpand, hminor, Matrix.det_mul_row]
  congr 1
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]
  rw [Fin.prod_univ_eq_prod_range (fun k => ((k + 1 : ℕ) : ℝ))]
  exact_mod_cast Finset.prod_range_add_one_eq_factorial m

theorem augmentedPochhammer_det (m : ℕ) (a : ℝ) :
    (augmentedPochhammer m a).det = ∏ i : Fin m, (i.val.factorial : ℝ) := by
  induction m generalizing a with
  | zero =>
    change (augmentedPochhammer 0 a : Matrix (Fin 1) (Fin 1) ℝ).det = 1
    rw [Matrix.det_fin_one]
    change augmentedPochhammer 0 a 0 (Fin.last 0) = 1
    exact augmentedPochhammer_last 0 a (0 : Fin 1)
  | succ m ih =>
    rw [augmentedPochhammer_det_succ, ih, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

end GaussianVandermonde
