module

public import Bernoulli.LogPhase
public import Bernoulli.ScaleRegimes
public import Bernoulli.PhaseScaleBounds

/-! Definition 1.17, normalized logarithmic branches, and the finite derivative
formulas used in Proposition 2.3. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric
open scoped NNReal

namespace CollisionTail

noncomputable def Bounds.Rminus (b : Bounds) : ℝ := min b.L b.U⁻¹
noncomputable def Bounds.Rtwo (b : Bounds) : ℝ := b.Rminus / 2
noncomputable def Bounds.derivativeBase (b : Bounds) : ℝ := max 1 (2 / b.Rminus)

theorem Bounds.Rminus_pos (b : Bounds) : 0 < b.Rminus :=
  lt_min b.L_pos (inv_pos.mpr b.U_pos)
theorem Bounds.Rtwo_pos (b : Bounds) : 0 < b.Rtwo := half_pos b.Rminus_pos

theorem Spatial.pole_lower (E : Spatial) (k : ℕ) : E.bounds.Rminus ≤ |E.rate k| := by
  rw [abs_of_pos (E.rate_pos k)]
  exact (min_le_left _ _).trans (E.rate_lower k).le

noncomputable def Discrete.temporalPole (E : Discrete) (k : ℕ) : ℝ :=
  if E.geometric k then -(E.beta k)⁻¹ else (E.alpha k)⁻¹

noncomputable def Discrete.temporalWeight (E : Discrete) (k : ℕ) : ℝ :=
  if E.geometric k then -1 else 1

theorem Discrete.temporalPole_lower (E : Discrete) (k : ℕ) :
    E.bounds.Rminus ≤ |E.temporalPole k| := by
  cases h : E.geometric k
  · simp only [temporalPole, h, Bool.false_eq_true, ite_false, abs_inv, abs_of_pos (E.alpha_pos k)]
    exact (min_le_left _ _).trans (E.bounds.L_lt_B₁.trans
      (E.bounds.B₁_lt_B₂.trans (E.alpha_inv_lower k))).le
  · simp only [temporalPole, h, ite_true, abs_neg, abs_inv, abs_of_pos (E.beta_pos k)]
    exact (min_le_right _ _).trans ((inv_lt_inv₀ E.bounds.U_pos (E.beta_pos k)).mpr (E.beta_upper k)).le

theorem Discrete.temporalWeight_abs (E : Discrete) (k : ℕ) : |E.temporalWeight k| ≤ 1 := by
  cases h : E.geometric k <;> simp [temporalWeight, h]

theorem Discrete.temporalWeight_div (E : Discrete) (k : ℕ) :
    E.temporalWeight k / E.temporalPole k = E.meanIncrement k := by
  cases h : E.geometric k <;> simp [temporalWeight, temporalPole, meanIncrement, h]

theorem Discrete.temporalWeight_div_sq (E : Discrete) (k : ℕ) :
    E.temporalWeight k / E.temporalPole k ^ 2 = E.varianceIncrement k := by
  cases h : E.geometric k <;> simp [temporalWeight, temporalPole, varianceIncrement, h]

noncomputable def Discrete.phase (E : Discrete) (t m : ℕ) : ℂ → ℂ :=
  LogPhase.phase 0
    (Sum.elim (fun k : Fin (m + 1) => E.rate k) (fun k : Fin t => E.temporalPole k))
    (Sum.elim (fun _ : Fin (m + 1) => -1) (fun k : Fin t => E.temporalWeight k))

noncomputable def Discrete.phaseJet (E : Discrete) (t m n : ℕ) : ℂ → ℂ :=
  LogPhase.jet 0
    (Sum.elim (fun k : Fin (m + 1) => E.rate k) (fun k : Fin t => E.temporalPole k))
    (Sum.elim (fun _ : Fin (m + 1) => -1) (fun k : Fin t => E.temporalWeight k)) n

noncomputable def Spatial.phase (E : Spatial) (t : ℝ≥0) (m : ℕ) : ℂ → ℂ :=
  LogPhase.phase (-(t : ℝ)) (fun k : Fin (m + 1) => E.rate k) (fun _ => -1)

noncomputable def Spatial.phaseJet (E : Spatial) (t : ℝ≥0) (m n : ℕ) : ℂ → ℂ :=
  LogPhase.jet (-(t : ℝ)) (fun k : Fin (m + 1) => E.rate k) (fun _ => -1) n

@[simp] theorem Spatial.phase_zero (E : Spatial) (t : ℝ≥0) (m : ℕ) : E.phase t m 0 = 0 :=
  LogPhase.phase_zero _ _ _

@[simp] theorem Discrete.phase_zero (E : Discrete) (t m : ℕ) : E.phase t m 0 = 0 :=
  LogPhase.phase_zero _ _ _

/-- Exact logarithmic expression (11), with log(1)=0. -/
theorem Spatial.phase_paper (E : Spatial) (t : ℝ≥0) (m : ℕ) (w : ℂ) :
    E.phase t m w = -(t : ℂ) * w -
      ∑ k ∈ Finset.range (m + 1), Complex.log (1 - w / (E.rate k : ℂ)) := by
  simp only [phase, LogPhase.phase, LogPhase.atom, Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_mul, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => Complex.log (1 - w / (E.rate k : ℂ))) (m + 1)]
  ring

/-- Exact discrete branch of (11), choosing the normalized branches term by term. -/
theorem Discrete.phase_paper (E : Discrete) (t m : ℕ) (w : ℂ) :
    E.phase t m w = -(∑ k ∈ Finset.range (m + 1), Complex.log (1 - w / (E.rate k : ℂ))) +
      ∑ k ∈ Finset.range t, if E.geometric k then -Complex.log (1 + (E.beta k : ℂ) * w)
        else Complex.log (1 - (E.alpha k : ℂ) * w) := by
  simp only [phase, LogPhase.phase, Complex.ofReal_zero, zero_mul, zero_add,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_mul, Finset.sum_neg_distrib, LogPhase.atom]
  rw [Fin.sum_univ_eq_sum_range (fun k => Complex.log (1 - w / (E.rate k : ℂ))) (m + 1)]
  rw [Fin.sum_univ_eq_sum_range (fun k => (E.temporalWeight k : ℂ) *
    Complex.log (1 - w / (E.temporalPole k : ℂ))) t]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  cases h : E.geometric k <;>
    simp [temporalWeight, temporalPole, h, div_eq_mul_inv, mul_comm]

theorem Discrete.phase_holomorphic (E : Discrete) (t m : ℕ) :
    DifferentiableOn ℂ (E.phase t m) (ball 0 E.bounds.Rminus) := by
  apply LogPhase.phase_differentiableOn
  intro i
  cases i with
  | inl k => exact E.toSpatial.pole_lower k
  | inr k => exact E.temporalPole_lower k

theorem Spatial.phase_holomorphic (E : Spatial) (t : ℝ≥0) (m : ℕ) :
    DifferentiableOn ℂ (E.phase t m) (ball 0 E.bounds.Rminus) :=
  LogPhase.phase_differentiableOn _ _ _ _ (fun k => E.pole_lower k)

theorem Discrete.phase_iteratedDeriv (E : Discrete) (t m n : ℕ) {w : ℂ}
    (hw : w ∈ ball 0 E.bounds.Rminus) :
    iteratedDeriv (n + 1) (E.phase t m) w = E.phaseJet t m n w := by
  apply LogPhase.iteratedDeriv_phase _ _ _ _ _ n hw
  intro i
  cases i with
  | inl k => exact E.toSpatial.pole_lower k
  | inr k => exact E.temporalPole_lower k

theorem Spatial.phase_iteratedDeriv (E : Spatial) (t : ℝ≥0) (m n : ℕ) {w : ℂ}
    (hw : w ∈ ball 0 E.bounds.Rminus) :
    iteratedDeriv (n + 1) (E.phase t m) w = E.phaseJet t m n w :=
  LogPhase.iteratedDeriv_phase (-(t : ℝ)) (fun k : Fin (m + 1) => E.rate k) (fun _ => -1)
    E.bounds.Rminus (fun k => E.pole_lower k) n hw

/-- Bound (74) before the deterministic endpoint-window conversion. -/
theorem Discrete.phaseJet_bound (E : Discrete) (t m n : ℕ) {w : ℂ}
    (hw : ‖w‖ ≤ E.bounds.Rtwo) :
    ‖E.phaseJet t m n w‖ ≤ (n.factorial : ℝ) * E.bounds.derivativeBase ^ (n + 1) *
      ((m : ℝ) + 1 + t) := by
  have hp : ∀ i : Fin (m + 1) ⊕ Fin t, E.bounds.Rminus ≤
      |Sum.elim (fun k : Fin (m + 1) => E.rate k) (fun k : Fin t => E.temporalPole k) i| := by
    intro i
    cases i with
    | inl k => exact E.toSpatial.pole_lower k
    | inr k => exact E.temporalPole_lower k
  have hc : ∀ i : Fin (m + 1) ⊕ Fin t,
      |Sum.elim (fun _ : Fin (m + 1) => (-1 : ℝ)) (fun k : Fin t => E.temporalWeight k) i| ≤ 1 := by
    intro i
    cases i with
    | inl k => norm_num
    | inr k => exact E.temporalWeight_abs k
  simpa only [phaseJet, Bounds.derivativeBase, Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one, abs_zero, add_zero] using
    LogPhase.jet_norm_bound 0 _ _ E.bounds.Rminus E.bounds.Rminus_pos hp hc n w hw

theorem Spatial.phaseJet_bound (E : Spatial) (t : ℝ≥0) (m n : ℕ) {w : ℂ}
    (hw : ‖w‖ ≤ E.bounds.Rtwo) :
    ‖E.phaseJet t m n w‖ ≤ (n.factorial : ℝ) * E.bounds.derivativeBase ^ (n + 1) *
      ((m : ℝ) + 1 + (t : ℝ)) := by
  simpa only [phaseJet, Bounds.derivativeBase, Fintype.card_fin, Nat.cast_add, Nat.cast_one, abs_neg, abs_of_nonneg (show 0 ≤ (t : ℝ) from t.property)] using
    LogPhase.jet_norm_bound (-(t : ℝ)) (fun k : Fin (m + 1) => E.rate k) (fun _ => -1)
      E.bounds.Rminus E.bounds.Rminus_pos (fun k => E.pole_lower k) (fun _ => by norm_num) n w hw

/-- Formula (57), identified with the real slope used in the scale estimates. -/
theorem Spatial.phaseJet_one_zero (E : Spatial) (C : Cesaro E.rate) (t : ℝ≥0) (m : ℕ) :
    E.phaseJet t m 0 0 = (((E.scales C).slope t m : ℝ) : ℂ) := by
  rw [phaseJet, LogPhase.jet_one_zero]
  congr 1
  simp only [ScaleData.slope, scales, neg_div, one_div, Finset.sum_neg_distrib,
    PrefixBounds.sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => (E.rate k)⁻¹) (m + 1)]
  ring

theorem Discrete.phaseJet_one_zero (E : Discrete) (C : Cesaro E.rate) (t m : ℕ) :
    E.phaseJet t m 0 0 = (((E.scales C).slope t m : ℝ) : ℂ) := by
  rw [phaseJet, LogPhase.jet_one_zero]
  congr 1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_div, one_div,
    Finset.sum_neg_distrib, temporalWeight_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => (E.rate k)⁻¹) (m + 1),
    Fin.sum_univ_eq_sum_range (fun k => E.meanIncrement k) t]
  dsimp [ScaleData.slope, scales, PrefixBounds.sum, meanSum]
  ring

/-- The second derivative at zero has the temporal correction from Definition 1.11. -/
theorem Spatial.phaseJet_two_zero (E : Spatial) (C : Cesaro E.rate) (t : ℝ≥0) (m : ℕ) :
    E.phaseJet t m 1 0 = (((E.scales C).curvature t m : ℝ) : ℂ) := by
  rw [phaseJet, LogPhase.jet_two_zero]
  congr 1
  simp only [neg_div, one_div, Finset.sum_neg_distrib, neg_neg, ← inv_pow]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((E.rate k)⁻¹) ^ 2) (m + 1)]
  simp only [ScaleData.curvature, scales, secondSum, sub_zero]

theorem Discrete.phaseJet_two_zero (E : Discrete) (C : Cesaro E.rate) (t m : ℕ) :
    E.phaseJet t m 1 0 = (((E.scales C).curvature t m : ℝ) : ℂ) := by
  rw [phaseJet, LogPhase.jet_two_zero]
  congr 1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_div, one_div,
    Finset.sum_neg_distrib, temporalWeight_div_sq, ← inv_pow]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((E.rate k)⁻¹) ^ 2) (m + 1),
    Fin.sum_univ_eq_sum_range (fun k => E.varianceIncrement k) t]
  dsimp [ScaleData.curvature, scales, Spatial.secondSum, correctionSum]
  ring

end CollisionTail
