module
public import Bernoulli.GaussianExteriorArea
public import Bernoulli.NilpotentPairPowers
public import Bernoulli.GaussianCollisionConstant

/-! Even and odd Gaussian polynomial coordinates in their original degree order. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Polynomial
open scoped Topology Matrix.Norms.Operator
namespace GaussianVandermonde

def parityEquiv (N : ℕ) : (Fin ((N + 1) / 2) ⊕ Fin (N / 2)) ≃ Fin N where
  toFun := Sum.elim (fun i => ⟨2 * i.val, by have := i.isLt; omega⟩)
    (fun j => ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
  invFun k := if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by have := k.isLt; omega⟩
    else Sum.inr ⟨k.val / 2, by have := k.isLt; omega⟩
  left_inv := by
    intro k
    cases k with
    | inl i => simp
    | inr j =>
      simp
      congr 1
      omega
  right_inv := by
    intro k
    dsimp
    split <;> apply Fin.ext <;> dsimp <;> omega

noncomputable def evenDirection (N : ℕ) (i : Fin ((N + 1) / 2)) : Space N :=
  basisVector N (parityEquiv N (Sum.inl i))

noncomputable def oddDirection (N : ℕ) (i : Fin (N / 2)) : Space N :=
  basisVector N (parityEquiv N (Sum.inr i))

noncomputable def gaussianVector (N : ℕ) : ℝ → Space N :=
  gaussianCombination (evenDirection N) (oddDirection N)

theorem evenDirection_left (N : ℕ) (i j : Fin ((N + 1) / 2)) :
    evenDirection N i (parityEquiv N (Sum.inl j)) = if j = i then 1 else 0 := by
  simp [evenDirection, basisVector, Pi.single_apply, (parityEquiv N).injective.eq_iff]

theorem evenDirection_right (N : ℕ) (i : Fin ((N + 1) / 2)) (j : Fin (N / 2)) :
    evenDirection N i (parityEquiv N (Sum.inr j)) = 0 := by
  simp [evenDirection, basisVector, (parityEquiv N).injective.eq_iff]

theorem oddDirection_left (N : ℕ) (i : Fin (N / 2)) (j : Fin ((N + 1) / 2)) :
    oddDirection N i (parityEquiv N (Sum.inl j)) = 0 := by
  simp [oddDirection, basisVector, (parityEquiv N).injective.eq_iff]

theorem oddDirection_right (N : ℕ) (i j : Fin (N / 2)) :
    oddDirection N i (parityEquiv N (Sum.inr j)) = if j = i then 1 else 0 := by
  simp [oddDirection, basisVector, Pi.single_apply, (parityEquiv N).injective.eq_iff]

theorem gaussianVector_left (N : ℕ) (x : ℝ) (i : Fin ((N + 1) / 2)) :
    gaussianVector N x (parityEquiv N (Sum.inl i)) = evenWeight i.val x := by
  simp only [gaussianVector, gaussianCombination, weightedCurve, Fintype.sum_sum_type,
    gaussianWeights, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, evenDirection_left, oddDirection_left, mul_zero,
    Finset.sum_const_zero, add_zero]
  simp

theorem gaussianVector_right (N : ℕ) (x : ℝ) (i : Fin (N / 2)) :
    gaussianVector N x (parityEquiv N (Sum.inr i)) = oddWeight i.val x := by
  simp only [gaussianVector, gaussianCombination, weightedCurve, Fintype.sum_sum_type,
    gaussianWeights, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, evenDirection_right, oddDirection_right, mul_zero,
    Finset.sum_const_zero, zero_add]
  simp

noncomputable def gaussianPolynomial (k : ℕ) : ℝ[X] :=
  if k % 2 = 0 then X ^ k else X ^ k - C ((k - 1 : ℕ) : ℝ) * X ^ (k - 2)

theorem gaussianPolynomial_monic_degree (k : ℕ) :
    (gaussianPolynomial k).Monic ∧ (gaussianPolynomial k).natDegree = k := by
  unfold gaussianPolynomial
  split
  · exact ⟨monic_X_pow _, natDegree_X_pow _⟩
  · rename_i hk
    have hkpos : 0 < k := by omega
    have hdeg : (C ((k - 1 : ℕ) : ℝ) * X ^ (k - 2) : ℝ[X]).natDegree < (X ^ k : ℝ[X]).natDegree := by
      apply natDegree_mul_le.trans_lt
      simp only [natDegree_C, natDegree_X_pow, zero_add]
      omega
    exact ⟨(monic_X_pow k).sub_of_left (degree_lt_degree hdeg),
      (natDegree_sub_eq_left_of_natDegree_lt hdeg).trans (natDegree_X_pow k)⟩

theorem gaussianVector_eq_polynomial (N : ℕ) (x : ℝ) (k : Fin N) :
    gaussianVector N x k = (gaussianPolynomial k.val).eval x * Real.exp (-x ^ 2 / 2) := by
  obtain ⟨s, rfl⟩ := (parityEquiv N).surjective k
  cases s with
  | inl i =>
    rw [gaussianVector_left]
    simp [parityEquiv, gaussianPolynomial, evenWeight]
  | inr j =>
    rw [gaussianVector_right]
    simp only [parityEquiv, Equiv.coe_fn_mk, Sum.elim_inr, gaussianPolynomial]
    have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right hmod]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, oddWeight]
    rw [show 2 * j.val + 1 - 1 = 2 * j.val by omega,
      show 2 * j.val + 1 - 2 = 2 * j.val - 1 by omega]
    push_cast
    rfl

theorem gaussianVector_determinant (N : ℕ) (z : Fin N → ℝ) :
    (Matrix.of fun i j => gaussianVector N (z i) j).det =
      (Matrix.vandermonde z).det * Real.exp (-(∑ i, (z i) ^ 2) / 2) := by
  simp_rw [gaussianVector_eq_polynomial]
  have hv := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde z
    (fun k : Fin N => gaussianPolynomial k.val)
    (fun k => (gaussianPolynomial_monic_degree k.val).2)
    (fun k => (gaussianPolynomial_monic_degree k.val).1)
  have he : (Matrix.of fun i j : Fin N => (gaussianPolynomial j.val).eval (z i) * Real.exp (-(z i) ^ 2 / 2)) =
      Matrix.of (fun i j : Fin N => Real.exp (-(z i) ^ 2 / 2) *
        (Matrix.of fun i j : Fin N => (gaussianPolynomial j.val).eval (z i)) i j) := by
    ext i j
    exact mul_comm _ _
  rw [he, Matrix.det_mul_column]
  rw [← hv, ← Real.exp_sum]
  have hs : (∑ i, -(z i) ^ 2 / 2) = -(∑ i, (z i) ^ 2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hs, mul_comm]

end GaussianVandermonde
