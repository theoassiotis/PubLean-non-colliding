module
public import Bernoulli.OrderedGaussianBasis
public import Mathlib.LinearAlgebra.Matrix.Block

/-! The fixed odd-coordinate rows reduce the exterior determinants to
ordinary square and augmented Gaussian moment matrices. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace GaussianVandermonde

theorem interleave_block_det (m : ℕ) (B : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.of fun i j => interleave
      (fun k => leftLinearCombination (evenOrderEquiv m) (fun l => B l k))
      (rightBasis (evenOrderEquiv m)) i j).det = B.det := by
  let e := evenOrderEquiv m
  let U := fun k => leftLinearCombination e (fun l => B l k)
  let V := rightBasis e
  let M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j => interleave U V i j
  have hL : ∀ i : Fin m, interleave U V (e (Sum.inl i)) = U i := by
    intro i
    have he : e (Sum.inl i) = ⟨2 * i.val, by omega⟩ := Fin.ext (evenOrderEquiv_left m i)
    rw [he, interleave_even]
  have hR : ∀ i : Fin m, interleave U V (e (Sum.inr i)) = V i := by
    intro i
    have he : e (Sum.inr i) = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (evenOrderEquiv_right m i)
    rw [he, interleave_odd]
  have hblock : M.submatrix e e = Matrix.fromBlocks B.transpose 0 0 1 := by
    ext s t
    cases s with
    | inl i =>
      cases t with
      | inl j => simpa only [M, Matrix.submatrix_apply, Matrix.of_apply, hL, U,
          Matrix.fromBlocks_apply₁₁, Matrix.transpose_apply] using! leftLinearCombination_left e (fun l => B l i) j
      | inr j => simpa only [M, Matrix.submatrix_apply, Matrix.of_apply, hL, U,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using! leftLinearCombination_right e (fun l => B l i) j
    | inr i =>
      cases t with
      | inl j => simpa only [M, Matrix.submatrix_apply, Matrix.of_apply, hR, V,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using! rightBasis_left e i j
      | inr j =>
        simp only [M, Matrix.submatrix_apply, Matrix.of_apply, hR, V, Matrix.fromBlocks_apply₂₂]
        rw [rightBasis_right]
        simp only [Matrix.one_apply, eq_comm]
  calc
    _ = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
    _ = B.det := by rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, Matrix.det_one, mul_one]

noncomputable def augmentColumns (m : ℕ) (B : Matrix (Fin (m + 1)) (Fin m) ℝ)
    (a : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (a i) (fun k => B i k) j

theorem interleave_augmented_block_det (m : ℕ) (B : Matrix (Fin (m + 1)) (Fin m) ℝ)
    (a : Fin (m + 1) → ℝ) :
    (Matrix.of fun i j : Fin (2 * m + 1) =>
      (Fin.snoc
        (interleave (fun k => leftLinearCombination (oddOrderEquiv m) (fun l => B l k))
          (rightBasis (oddOrderEquiv m)))
        (leftLinearCombination (oddOrderEquiv m) a) : Fin (2 * m + 1) → Space (2 * m + 1)) i j).det =
      (augmentColumns m B a).det := by
  let e := oddOrderEquiv m
  let U := fun k => leftLinearCombination e (fun l => B l k)
  let V := rightBasis e
  let W := leftLinearCombination e a
  let rows : Fin (2 * m + 1) → Space (2 * m + 1) := Fin.snoc (interleave U V) W
  let M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ := Matrix.of fun i j => rows i j
  have hL : ∀ i : Fin (m + 1), rows (e (Sum.inl i)) = Fin.lastCases W U i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have he : e (Sum.inl (Fin.last m)) = Fin.last (2 * m) := by
        apply Fin.ext
        simpa only [Fin.val_last] using oddOrderEquiv_left m (Fin.last m)
      simp only [rows, he, Fin.snoc_last, Fin.lastCases_last]
    · have he : e (Sum.inl j.castSucc) = Fin.castSucc (⟨2 * j.val, by omega⟩ : Fin (2 * m)) := by
        apply Fin.ext
        exact oddOrderEquiv_left m j.castSucc
      simp only [rows, he, Fin.snoc_castSucc, interleave_even, Fin.lastCases_castSucc]
  have hR : ∀ i : Fin m, rows (e (Sum.inr i)) = V i := by
    intro i
    have he : e (Sum.inr i) = Fin.castSucc (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) := by
      apply Fin.ext
      exact oddOrderEquiv_right m i
    simp only [rows, he, Fin.snoc_castSucc, interleave_odd]
  have hblock : M.submatrix e e = Matrix.fromBlocks (augmentColumns m B a).transpose 0 0 1 := by
    ext s t
    cases s with
    | inl i =>
      cases t with
      | inl j =>
        change rows (e (Sum.inl i)) (e (Sum.inl j)) = augmentColumns m B a j i
        rw [hL]
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simpa only [Fin.lastCases_last, augmentColumns, Matrix.of_apply] using leftLinearCombination_left e a j
        · simpa only [Fin.lastCases_castSucc, augmentColumns, Matrix.of_apply] using leftLinearCombination_left e (fun l => B l k) j
      | inr j =>
        change rows (e (Sum.inl i)) (e (Sum.inr j)) = 0
        rw [hL]
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simpa only [Fin.lastCases_last] using leftLinearCombination_right e a j
        · simpa only [Fin.lastCases_castSucc] using leftLinearCombination_right e (fun l => B l k) j
    | inr i =>
      cases t with
      | inl j => simpa only [M, Matrix.submatrix_apply, Matrix.of_apply, hR, V,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using! rightBasis_left e i j
      | inr j =>
        change rows (e (Sum.inr i)) (e (Sum.inr j)) = (1 : Matrix (Fin m) (Fin m) ℝ) i j
        rw [hR]
        dsimp only [V]
        rw [rightBasis_right]
        simp only [Matrix.one_apply, eq_comm]
  calc
    _ = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
    _ = _ := by rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, Matrix.det_one, mul_one]

end GaussianVandermonde
