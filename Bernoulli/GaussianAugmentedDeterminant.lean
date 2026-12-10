module
public import Bernoulli.PairedBlockDeterminant
public import Bernoulli.PochhammerAugmentedDeterminant

/-! Evaluation of the odd Gaussian moment determinant. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
namespace GaussianVandermonde

noncomputable def gaussianAugmentedMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  augmentColumns m (Matrix.of fun i j => 2 * Real.Gamma ((i.val : ℝ) + j.val + 1 / 2))
    (fun i => ∫ t, evenWeight i.val t)

theorem gaussianAugmentedMatrix_det (m : ℕ) :
    (gaussianAugmentedMatrix m).det = Real.sqrt 2 * (2 : ℝ) ^ m *
      (∏ i : Fin (m + 1), Real.Gamma ((i.val : ℝ) + 1 / 2)) *
      ∏ i : Fin m, (i.val.factorial : ℝ) := by
  let c : Fin (m + 1) → ℝ := Fin.lastCases (Real.sqrt 2) (fun _ => 2)
  have he : gaussianAugmentedMatrix m = Matrix.of (fun i j : Fin (m + 1) =>
      Real.Gamma ((i.val : ℝ) + 1 / 2) *
        (Matrix.of fun i j : Fin (m + 1) => c j * augmentedPochhammer m (1 / 2) i j) i j) := by
    ext i j
    dsimp only [gaussianAugmentedMatrix, augmentColumns, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.lastCases_last, integral_evenWeight, c, augmentedPochhammer_last]
      ring
    · simp only [Fin.lastCases_castSucc, c, augmentedPochhammer_cast]
      rw [show (i.val : ℝ) + k.val + 1 / 2 = ((i.val : ℝ) + 1 / 2) + k.val by ring,
        gamma_add_nat _ (by positivity) k.val]
      rw [show (1 / 2 : ℝ) + i.val = (i.val : ℝ) + 1 / 2 by ring]
      ring
  rw [he, Matrix.det_mul_column, Matrix.det_mul_row, augmentedPochhammer_det]
  have hc : (∏ j, c j) = (2 : ℝ) ^ m * Real.sqrt 2 := by
    rw [Fin.prod_univ_castSucc]
    simp [c]
  rw [hc]
  ring

end GaussianVandermonde
