module

public import Bernoulli.PhaseRegimes
public import Bernoulli.GeneralContours

/-! The normalized logarithmic phase has exactly the branch-free exponential
used in the previously proved contour formula (56). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Inhomogeneous
open scoped NNReal

namespace CollisionTail

theorem Spatial.exp_spatialLog (E : Spatial) (m : ℕ) {w : ℂ}
    (hw : ‖w‖ < E.bounds.Rminus) :
    Complex.exp (∑ k ∈ Finset.range (m + 1), Complex.log (1 - w / (E.rate k : ℂ))) =
      rho E.rate (m + 1) w := by
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  exact Complex.exp_log (Complex.slitPlane_ne_zero
    (LogPhase.argument_slitPlane (E.rate k) w (hw.trans_le (E.pole_lower k))))

/-- Equation (56), continuous time, on the normalized analytic phase domain. -/
theorem Spatial.exp_phase (E : Spatial) (t : ℝ≥0) (m : ℕ) {w : ℂ}
    (hw : w ∈ ball 0 E.bounds.Rminus) :
    Complex.exp (E.phase t m w) = Complex.exp (-(t : ℂ) * w) / rho E.rate (m + 1) w := by
  rw [E.phase_paper, Complex.exp_sub, E.exp_spatialLog m]
  simpa only [mem_ball_iff_norm, sub_zero] using hw

private theorem Discrete.exp_temporalLog (E : Discrete) (k : ℕ) {w : ℂ}
    (hw : ‖w‖ < E.bounds.Rminus) :
    Complex.exp (if E.geometric k then -Complex.log (1 + (E.beta k : ℂ) * w)
      else Complex.log (1 - (E.alpha k : ℂ) * w)) = Mixed.multiplier E.toMixed k w := by
  have hn := Complex.slitPlane_ne_zero (LogPhase.argument_slitPlane (E.temporalPole k) w
    (hw.trans_le (E.temporalPole_lower k)))
  cases h : E.geometric k
  · simp only [temporalPole, h, Bool.false_eq_true, ite_false, Complex.ofReal_inv,
      div_eq_mul_inv, inv_inv] at hn
    rw [mul_comm w] at hn
    simp only [h, Bool.false_eq_true, ite_false, Mixed.multiplier, toMixed]
    exact Complex.exp_log hn
  · simp only [temporalPole, h, ite_true, Complex.ofReal_neg, Complex.ofReal_inv,
      div_eq_mul_inv, inv_neg, inv_inv, mul_neg, sub_neg_eq_add] at hn
    rw [mul_comm w] at hn
    simp only [h, ite_true, Mixed.multiplier, toMixed]
    rw [Complex.exp_neg, Complex.exp_log hn]

/-- Equation (56), mixed discrete time, using the same single-particle multipliers. -/
theorem Discrete.exp_phase (E : Discrete) (t m : ℕ) {w : ℂ}
    (hw : w ∈ ball 0 E.bounds.Rminus) :
    Complex.exp (E.phase t m w) = Mixed.spectralProduct E.toMixed 0 t w / rho E.rate (m + 1) w := by
  have hn : ‖w‖ < E.bounds.Rminus := by simpa only [mem_ball_iff_norm, sub_zero] using hw
  rw [E.phase_paper, Complex.exp_add, Complex.exp_neg, E.toSpatial.exp_spatialLog m hn,
    Complex.exp_sum]
  have hp : (∏ k ∈ Finset.range t,
      Complex.exp (if E.geometric k then -Complex.log (1 + (E.beta k : ℂ) * w)
        else Complex.log (1 - (E.alpha k : ℂ) * w))) = Mixed.spectralProduct E.toMixed 0 t w := by
    apply Finset.prod_congr rfl
    intro k _
    simpa only [Nat.zero_add] using E.exp_temporalLog k hn
  rw [hp]
  ring

end CollisionTail
