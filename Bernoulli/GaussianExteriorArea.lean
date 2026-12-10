module
public import Bernoulli.WeightedGrassmannCurve

/-! The full exterior area of Gaussian monomials has only even--odd pairs.
The symmetric even--even contribution vanishes by the square-zero relation. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Operator
namespace GaussianVandermonde

noncomputable def gaussianWeights (E O : ℕ) : (Fin E ⊕ Fin O) → ℝ → ℝ :=
  Sum.elim (fun i => evenWeight i.val) (fun j => oddWeight j.val)

theorem gaussianWeights_integrable (E O : ℕ) (i : Fin E ⊕ Fin O) :
    Integrable (gaussianWeights E O i) := by
  cases i with
  | inl i => exact evenWeight_integrable _
  | inr j => exact oddWeight_integrable _

theorem gaussianWeights_continuous (E O : ℕ) (i : Fin E ⊕ Fin O) :
    Continuous (gaussianWeights E O i) := by
  cases i with
  | inl i => exact evenWeight_continuous _
  | inr j => exact oddWeight_continuous _

noncomputable def gaussianCombination {N E O : ℕ} (u : Fin E → Space N) (v : Fin O → Space N) :
    ℝ → Space N := weightedCurve (gaussianWeights E O) (Sum.elim u v)

theorem gaussianCombination_integrable {N E O : ℕ} (u : Fin E → Space N) (v : Fin O → Space N) :
    Integrable (gaussianCombination u v) := weightedCurve_integrable _ (gaussianWeights_integrable E O)

theorem gaussianCombination_continuous {N E O : ℕ} (u : Fin E → Space N) (v : Fin O → Space N) :
    Continuous (gaussianCombination u v) := weightedCurve_continuous _ (gaussianWeights_continuous E O)

theorem gaussianCombination_total {N E O : ℕ} (u : Fin E → Space N) (v : Fin O → Space N) :
    (∫ t, curve (gaussianCombination u v) t) =
      creation N (∑ i, (∫ t, evenWeight i.val t) • u i) := by
  rw [gaussianCombination, total_curve_weightedCurve _ (gaussianWeights_integrable E O)]
  simp only [Fintype.sum_sum_type, gaussianWeights, Sum.elim_inl, Sum.elim_inr,
    integral_oddWeight, zero_smul, Finset.sum_const_zero, add_zero, map_sum, map_smul]

theorem gaussian_even_even_area_zero {N E : ℕ} (u : Fin E → Space N) :
    (∑ i, ∑ j, ((∫ t, evenWeight i.val t) * (∫ t, evenWeight j.val t) / 2) •
      (creation N (u i) * creation N (u j))) = 0 := by
  calc
    _ = (1 / 2 : ℝ) • (∑ i, ∑ j, ((∫ t, evenWeight i.val t) * (∫ t, evenWeight j.val t)) •
        (creation N (u i) * creation N (u j))) := by
      simp only [Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ring
    _ = _ := by rw [← sum_creation_product, creation_square, smul_zero]

theorem gaussian_odd_even_area_swap {N E O : ℕ} (u : Fin E → Space N) (v : Fin O → Space N) :
    (∑ j, ∑ i, -Real.Gamma ((j.val : ℝ) + i.val + 1 / 2) •
      (creation N (v j) * creation N (u i))) =
    ∑ i, ∑ j, Real.Gamma ((i.val : ℝ) + j.val + 1 / 2) •
      (creation N (u i) * creation N (v j)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [eq_neg_of_add_eq_zero_left (creation_anticommute N (v j) (u i)), neg_smul, smul_neg, neg_neg]
  congr 2
  ring

theorem gaussianCombination_area {N E O : ℕ} (u : Fin E → Space N) (v : Fin O → Space N) :
    (∫ t, primitive (gaussianCombination u v) t * curve (gaussianCombination u v) t) =
      ∑ j, creation N (∑ i, (2 * Real.Gamma ((i.val : ℝ) + j.val + 1 / 2)) • u i) * creation N (v j) := by
  rw [gaussianCombination, total_area_weightedCurve _
    (gaussianWeights_integrable E O) (gaussianWeights_continuous E O)]
  simp only [Fintype.sum_sum_type, gaussianWeights, Sum.elim_inl, Sum.elim_inr,
    scalarPair_even_even, scalarPair_even_odd, scalarPair_odd_even, scalarPair_odd_odd,
    zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
  rw [gaussian_even_even_area_zero, gaussian_odd_even_area_swap, zero_add]
  rw [← two_smul ℝ]
  simp only [Finset.smul_sum, smul_smul, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]

end GaussianVandermonde
