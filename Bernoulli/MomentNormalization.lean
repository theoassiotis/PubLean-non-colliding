module
public import Bernoulli.DecouplingIdentities

/-! Quantitative denominator bounds and normalization of local and
complementary errors. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory
namespace Saddle

theorem half_power_cancel (b : ℝ) (hb : 0 < b) :
    b ^ (-(1 / 2 : ℝ)) * b ^ (1 / 2 : ℝ) = 1 := by
  rw [← Real.rpow_add hb]
  norm_num

theorem gaussian_scale_identity (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u b : ℝ) (hb : 0 < b) (hr : 0 < rate m) :
    Real.exp (f (u : ℂ)).re = rate m * Real.sqrt (2 * Real.pi) * b ^ (1 / 2 : ℝ) *
      ‖gaussianLocalMoment rate m f u b 0‖ := by
  rw [gaussianLocalMoment_zero_norm rate m f u b hb hr]
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
  have hpow := half_power_cancel b hb
  symm
  calc
    _ = Real.exp (f (u : ℂ)).re * (Real.sqrt (2 * Real.pi) ^ 2 / (2 * Real.pi)) *
        (b ^ (-(1 / 2 : ℝ)) * b ^ (1 / 2 : ℝ)) := by
      field_simp
    _ = _ := by rw [hsq, hpow, div_self (by positivity : 2 * Real.pi ≠ 0), mul_one, mul_one]

theorem denominator_lower (P J L E : ℂ) (hfull : P = J + E)
    (hj : ‖J - L‖ ≤ ‖L‖ / 4) (he : ‖E‖ ≤ ‖L‖ / 4) :
    3 / 4 * ‖L‖ ≤ ‖J‖ ∧ ‖L‖ / 2 ≤ ‖P‖ ∧ ‖E‖ ≤ ‖J‖ / 2 ∧ ‖P - L‖ ≤ ‖L‖ / 2 := by
  have hJ := norm_le_insert' L J
  rw [norm_sub_rev L J] at hJ
  have hPL : ‖P - L‖ ≤ ‖L‖ / 2 := by
    have hh := norm_add_le (J - L) E
    rw [show J - L + E = P - L by rw [hfull]; ring] at hh
    linarith
  have hP := norm_le_insert' L P
  rw [norm_sub_rev L P] at hP
  exact ⟨by linarith, by linarith, by linarith [norm_nonneg L], hPL⟩

theorem ratio_error (J P L M : ℂ) (hP : P ≠ 0) :
    ‖J / P - M‖ ≤ (‖J - M * L‖ + ‖M‖ * ‖P - L‖) / ‖P‖ := by
  have he : J / P - M = ((J - M * L) + M * (L - P)) / P := by field_simp; ring
  rw [he, norm_div]
  exact div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans_eq (by rw [norm_mul, norm_sub_rev L P])) (norm_nonneg P)

end Saddle
namespace CollisionTail
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : DecouplingModel T)

noncomputable def DecouplingModel.leading (t : T) (m : ℕ) : ℂ :=
  Saddle.gaussianLocalMoment M.scales.spatial.rate m (M.phase t m) (saddle (M.phase t m))
    (saddleCurvature (M.phase t m)) 0

theorem DecouplingModel.leading_pos (t : T) (m : ℕ) (hb : 0 < saddleCurvature (M.phase t m)) :
    0 < ‖M.leading t m‖ := by
  rw [DecouplingModel.leading, Saddle.gaussianLocalMoment_zero_norm _ _ _ _ _ hb (M.scales.spatial.rate_pos m)]
  have hrate := M.scales.spatial.rate_pos m
  have hpi := Real.pi_pos
  positivity

theorem DecouplingModel.local_relative_error (t : T) (m : ℕ) (K Q r : ℝ)
    (C : SaddleCertificate M.scales M.phase t m K Q r) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hr₁ : r ≤ 1) (hδr : phaseCutoff (M.phase t m) ≤ r)
    (hδQ : Q * phaseCutoff (M.phase t m) ≤ 1 / 4) (n : ℕ) :
    ‖Saddle.localMoment M.scales.spatial.rate m (M.phase t m) (saddle (M.phase t m))
        (phaseCutoff (M.phase t m)) n -
      Saddle.gaussianLocalMoment M.scales.spatial.rate m (M.phase t m) (saddle (M.phase t m))
        (saddleCurvature (M.phase t m)) n‖ ≤
      (Saddle.localErrorConstant K Q n / Real.sqrt (2 * Real.pi) *
        (saddleCurvature (M.phase t m)) ^ (-((n : ℝ) + 1) / 2)) * ‖M.leading t m‖ := by
  have hh := C.localMoment_error hK hQ hr₁ hδr hδQ (M.small_holomorphic t m) n
  apply hh.trans_eq
  rw [DecouplingModel.leading, Saddle.gaussianLocalMoment_zero_norm _ _ _ _ _ C.curvature_pos
    (M.scales.spatial.rate_pos m)]
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hp : (saddleCurvature (M.phase t m)) ^ (-((n : ℝ) + 2) / 2) =
      (saddleCurvature (M.phase t m)) ^ (-((n : ℝ) + 1) / 2) *
        (saddleCurvature (M.phase t m)) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add C.curvature_pos]
    congr 1
    ring
  rw [hp]
  field_simp

end CollisionTail
