module
public import Bernoulli.GaussianAugmentedDeterminant

/-! Both parity evaluations of the Gaussian--Vandermonde chamber integral. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Operator
namespace GaussianVandermonde

noncomputable def gaussianChamberIntegral (N : ℕ) : ℝ :=
  ∫ z in {z : Fin N → ℝ | StrictMono z}, (Matrix.of fun i j => gaussianVector N (z i) j).det

theorem gaussianChamberIntegral_even (m : ℕ) :
    gaussianChamberIntegral (2 * m) = (gaussianPairMatrix m).det := by
  let e := evenOrderEquiv m
  have hbas := gaussianBasis_eq_vector e (evenOrderEquiv_left m) (evenOrderEquiv_right m)
  rw [gaussianChamberIntegral, ← hbas,
    deBruijn_even (gaussianCombination_integrable _ _) (gaussianCombination_continuous _ _),
    gaussianCombination_area]
  change volumeCLM (2 * m) ((m.factorial : ℝ)⁻¹ •
    (∑ j, creation (2 * m) (leftLinearCombination e (fun i => gaussianPairMatrix m i j)) *
      creation (2 * m) (rightBasis e j)) ^ m) = _
  rw [paired_creation_det_even, interleave_block_det]

theorem gaussianChamberIntegral_odd (m : ℕ) :
    gaussianChamberIntegral (2 * m + 1) = (gaussianAugmentedMatrix m).det := by
  let e := oddOrderEquiv m
  let B : Matrix (Fin (m + 1)) (Fin m) ℝ :=
    Matrix.of fun i j => 2 * Real.Gamma ((i.val : ℝ) + j.val + 1 / 2)
  have hbas := gaussianBasis_eq_vector e (oddOrderEquiv_left m) (oddOrderEquiv_right m)
  rw [gaussianChamberIntegral, ← hbas,
    deBruijn_odd (gaussianCombination_integrable _ _) (gaussianCombination_continuous _ _),
    gaussianCombination_area, gaussianCombination_total]
  change volumeCLM (2 * m + 1) (((m.factorial : ℝ)⁻¹ •
    (∑ j, creation (2 * m + 1) (leftLinearCombination e
      (fun i : Fin (m + 1) => B i j)) *
      creation (2 * m + 1) (rightBasis e j)) ^ m) *
      creation (2 * m + 1) (leftLinearCombination e (fun i => ∫ t, evenWeight i.val t))) = _
  rw [paired_creation_det_odd, interleave_augmented_block_det]
  rfl

theorem gaussianChamberIntegral_even_value (m : ℕ) :
    gaussianChamberIntegral (2 * m) = (2 : ℝ) ^ m *
      ((∏ i : Fin m, Real.Gamma ((i.val : ℝ) + 1 / 2)) * ∏ i : Fin m, (i.val.factorial : ℝ)) := by
  rw [gaussianChamberIntegral_even, gaussianPairMatrix_det]

theorem gaussianChamberIntegral_odd_value (m : ℕ) :
    gaussianChamberIntegral (2 * m + 1) = Real.sqrt 2 * (2 : ℝ) ^ m *
      (∏ i : Fin (m + 1), Real.Gamma ((i.val : ℝ) + 1 / 2)) * ∏ i : Fin m, (i.val.factorial : ℝ) := by
  rw [gaussianChamberIntegral_odd, gaussianAugmentedMatrix_det]

theorem gaussianCollisionConstant_eq_chamberIntegral (N : ℕ) :
    CollisionTail.gaussianCollisionConstant N =
      (2 * Real.pi) ^ (-(N : ℝ) / 2) * gaussianChamberIntegral N := by
  unfold CollisionTail.gaussianCollisionConstant CollisionTail.gaussianChamberExpectationReal
  congr 1
  simp only [one_mul]
  rw [← integral_indicator (CollisionTail.realChamber_measurable N)]
  have hp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).symm
  rw [← hp.integral_comp']
  rw [gaussianChamberIntegral, ← integral_indicator]
  · apply integral_congr_ae
    filter_upwards with z
    simp only [MeasurableEquiv.symm_symm]
    by_cases hz : StrictMono z
    · have hmem : (MeasurableEquiv.toLp 2 (Fin N → ℝ)) z ∈ CollisionTail.realChamber N := hz
      simp only [Set.indicator_of_mem hmem,
        Set.indicator_of_mem (show z ∈ {z : Fin N → ℝ | StrictMono z} from hz)]
      rw [gaussianVector_determinant]
      simp only [CollisionTail.vandermonde, EuclideanSpace.real_norm_sq_eq]
      rfl
    · have hmem : (MeasurableEquiv.toLp 2 (Fin N → ℝ)) z ∉ CollisionTail.realChamber N := hz
      simp only [Set.indicator_of_notMem hmem,
        Set.indicator_of_notMem (show z ∉ {z : Fin N → ℝ | StrictMono z} from hz)]
  · have hh := CollisionTail.realChamber_measurable N
    exact hh.preimage (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurable

end GaussianVandermonde
