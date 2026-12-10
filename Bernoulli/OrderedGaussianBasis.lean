module
public import Bernoulli.PairedCreationDeterminant

/-! Coordinate bases for the even/odd determinant evaluations. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped Matrix.Norms.Operator
namespace GaussianVandermonde

def evenOrderEquiv (m : ℕ) : (Fin m ⊕ Fin m) ≃ Fin (2 * m) :=
  (Equiv.sumCongr (finCongr (by omega : m = (2 * m + 1) / 2))
    (finCongr (by omega : m = (2 * m) / 2))).trans (parityEquiv (2 * m))

def oddOrderEquiv (m : ℕ) : (Fin (m + 1) ⊕ Fin m) ≃ Fin (2 * m + 1) :=
  (Equiv.sumCongr (finCongr (by omega : m + 1 = (2 * m + 1 + 1) / 2))
    (finCongr (by omega : m = (2 * m + 1) / 2))).trans (parityEquiv (2 * m + 1))

theorem evenOrderEquiv_left (m : ℕ) (i : Fin m) : (evenOrderEquiv m (Sum.inl i)).val = 2 * i.val := rfl
theorem evenOrderEquiv_right (m : ℕ) (i : Fin m) : (evenOrderEquiv m (Sum.inr i)).val = 2 * i.val + 1 := rfl
theorem oddOrderEquiv_left (m : ℕ) (i : Fin (m + 1)) : (oddOrderEquiv m (Sum.inl i)).val = 2 * i.val := rfl
theorem oddOrderEquiv_right (m : ℕ) (i : Fin m) : (oddOrderEquiv m (Sum.inr i)).val = 2 * i.val + 1 := rfl

noncomputable def leftBasis {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N) (i : Fin E) : Space N :=
  basisVector N (e (Sum.inl i))

noncomputable def rightBasis {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N) (i : Fin O) : Space N :=
  basisVector N (e (Sum.inr i))

theorem leftBasis_left {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N) (i j : Fin E) :
    leftBasis e i (e (Sum.inl j)) = if j = i then 1 else 0 := by
  simp [leftBasis, basisVector, Pi.single_apply, e.injective.eq_iff]

theorem leftBasis_right {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N) (i : Fin E) (j : Fin O) :
    leftBasis e i (e (Sum.inr j)) = 0 := by simp [leftBasis, basisVector, e.injective.eq_iff]

theorem rightBasis_left {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N) (i : Fin O) (j : Fin E) :
    rightBasis e i (e (Sum.inl j)) = 0 := by simp [rightBasis, basisVector, e.injective.eq_iff]

theorem rightBasis_right {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N) (i j : Fin O) :
    rightBasis e i (e (Sum.inr j)) = if j = i then 1 else 0 := by
  simp [rightBasis, basisVector, Pi.single_apply, e.injective.eq_iff]

theorem gaussianBasis_left {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N) (x : ℝ) (i : Fin E) :
    gaussianCombination (leftBasis e) (rightBasis e) x (e (Sum.inl i)) = evenWeight i.val x := by
  simp only [gaussianCombination, weightedCurve, Fintype.sum_sum_type,
    gaussianWeights, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, leftBasis_left, rightBasis_left, mul_zero, Finset.sum_const_zero, add_zero]
  simp

theorem gaussianBasis_right {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N) (x : ℝ) (i : Fin O) :
    gaussianCombination (leftBasis e) (rightBasis e) x (e (Sum.inr i)) = oddWeight i.val x := by
  simp only [gaussianCombination, weightedCurve, Fintype.sum_sum_type,
    gaussianWeights, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, leftBasis_right, rightBasis_right, mul_zero, Finset.sum_const_zero, zero_add]
  simp

theorem gaussianBasis_eq_vector {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N)
    (he : ∀ i, (e (Sum.inl i)).val = 2 * i.val)
    (ho : ∀ j, (e (Sum.inr j)).val = 2 * j.val + 1) :
    gaussianCombination (leftBasis e) (rightBasis e) = gaussianVector N := by
  funext x k
  obtain ⟨s, rfl⟩ := e.surjective k
  cases s with
  | inl i =>
    rw [gaussianBasis_left, gaussianVector_eq_polynomial, he]
    simp [gaussianPolynomial, evenWeight]
  | inr j =>
    rw [gaussianBasis_right, gaussianVector_eq_polynomial, ho]
    have hm : (2 * j.val + 1) % 2 ≠ 0 := by omega
    simp only [gaussianPolynomial, ite_eq_right hm, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, oddWeight]
    rw [show 2 * j.val + 1 - 1 = 2 * j.val by omega,
      show 2 * j.val + 1 - 2 = 2 * j.val - 1 by omega]
    push_cast
    rfl

noncomputable def leftLinearCombination {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N)
    (a : Fin E → ℝ) : Space N := ∑ i, a i • leftBasis e i

theorem leftLinearCombination_left {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N)
    (a : Fin E → ℝ) (j : Fin E) : leftLinearCombination e a (e (Sum.inl j)) = a j := by
  simp [leftLinearCombination, Finset.sum_apply, Pi.smul_apply, leftBasis_left]

theorem leftLinearCombination_right {N E O : ℕ} (e : (Fin E ⊕ Fin O) ≃ Fin N)
    (a : Fin E → ℝ) (j : Fin O) : leftLinearCombination e a (e (Sum.inr j)) = 0 := by
  simp [leftLinearCombination, Finset.sum_apply, Pi.smul_apply, leftBasis_right]

end GaussianVandermonde
