module
public import Bernoulli.PhaseExponential
public import Bernoulli.SpliceRegimes

/-! The branch-free phase weight on the entire contour, including Bernoulli
zeros. Its equality with exp(F) requires only the actual logarithmic domain. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Inhomogeneous
open scoped NNReal

namespace LogPhase

theorem argument_ne_zero (a : ℝ) (w : ℂ) (ha : a ≠ 0) (hw : w ≠ (a : ℂ)) :
    1 - w / (a : ℂ) ≠ 0 := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have heq : 1 - w / (a : ℂ) = ((a : ℂ) - w) / (a : ℂ) := by field_simp
  rw [heq]
  exact div_ne_zero (sub_ne_zero.mpr hw.symm) haC

end LogPhase
namespace CollisionTail

noncomputable def Spatial.phaseWeight (E : Spatial) (t : ℝ≥0) (m : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (-(t : ℂ) * w) / rho E.rate (m + 1) w
noncomputable def Discrete.phaseWeight (E : Discrete) (t m : ℕ) (w : ℂ) : ℂ :=
  Mixed.spectralProduct E.toMixed 0 t w / rho E.rate (m + 1) w

theorem Spatial.exp_spatialLog_of_avoids (E : Spatial) (m : ℕ) (w : ℂ)
    (hw : ∀ k, w ≠ (E.rate k : ℂ)) :
    Complex.exp (∑ k ∈ Finset.range (m + 1), Complex.log (1 - w / (E.rate k : ℂ))) =
      rho E.rate (m + 1) w := by
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  exact Complex.exp_log (LogPhase.argument_ne_zero _ _ (E.rate_pos k).ne' (hw k))

theorem Spatial.exp_phase_on_domain (E : Spatial) (t : ℝ≥0) (m : ℕ) (w : ℂ)
    (hw : w ∈ E.descentDomain) : Complex.exp (E.phase t m w) = E.phaseWeight t m w := by
  rw [E.phase_paper, Complex.exp_sub, E.exp_spatialLog_of_avoids m w hw]
  rfl

theorem Discrete.exp_temporalLog_on_domain (E : Discrete) (k : ℕ) (w : ℂ)
    (hw : w ≠ (E.temporalPole k : ℂ)) :
    Complex.exp (if E.geometric k then -Complex.log (1 + (E.beta k : ℂ) * w)
      else Complex.log (1 - (E.alpha k : ℂ) * w)) = Mixed.multiplier E.toMixed k w := by
  have hn := LogPhase.argument_ne_zero (E.temporalPole k) w (E.temporalPole_ne_zero k) hw
  cases h : E.geometric k
  · simp only [Discrete.temporalPole, h, Bool.false_eq_true, ite_false, Complex.ofReal_inv,
      div_eq_mul_inv, inv_inv] at hn
    rw [mul_comm w] at hn
    simp only [h, Bool.false_eq_true, ite_false, Mixed.multiplier, Discrete.toMixed]
    exact Complex.exp_log hn
  · simp only [Discrete.temporalPole, h, ite_true, Complex.ofReal_neg, Complex.ofReal_inv,
      div_eq_mul_inv, inv_neg, inv_inv, mul_neg, sub_neg_eq_add] at hn
    rw [mul_comm w] at hn
    simp only [h, ite_true, Mixed.multiplier, Discrete.toMixed]
    rw [Complex.exp_neg, Complex.exp_log hn]

theorem Discrete.exp_phase_on_domain (E : Discrete) (t m : ℕ) (w : ℂ)
    (hw : w ∈ E.descentDomain) : Complex.exp (E.phase t m w) = E.phaseWeight t m w := by
  rw [E.phase_paper, Complex.exp_add, Complex.exp_neg, E.toSpatial.exp_spatialLog_of_avoids m w hw.1,
    Complex.exp_sum]
  have hp : (∏ k ∈ Finset.range t,
      Complex.exp (if E.geometric k then -Complex.log (1 + (E.beta k : ℂ) * w)
        else Complex.log (1 - (E.alpha k : ℂ) * w))) = Mixed.spectralProduct E.toMixed 0 t w := by
    apply Finset.prod_congr rfl
    intro k _
    simpa only [Nat.zero_add] using E.exp_temporalLog_on_domain k w (hw.2 k)
  rw [hp, Discrete.phaseWeight]
  ring

variable {E : Spatial} {Ω : Set ℂ} {f : ℂ → ℂ} {u θ : ℝ}

theorem SpliceCertificate.rho_ne_zero (C : SpliceCertificate E Ω f u θ) (n : ℕ) (w : ℂ)
    (hw : w ∈ C.admissibleCurve.curve.trace) : rho E.rate n w ≠ 0 := by
  apply Inhomogeneous.rho_ne_zero E.rate n w (fun k => (E.rate_pos k).ne')
  intro k heq
  apply C.admissibleCurve.avoids_rate k
  rwa [heq] at hw

theorem Spatial.phaseWeight_continuousOn (E : Spatial) (t : ℝ≥0) (m : ℕ) {u θ : ℝ}
    (C : SpliceCertificate E E.descentDomain (E.phase t m) u θ) :
    ContinuousOn (E.phaseWeight t m) C.admissibleCurve.curve.trace :=
  (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
    (rho_differentiable E.rate (m + 1)).continuous.continuousOn (fun w hw => C.rho_ne_zero _ w hw)

theorem Discrete.phaseWeight_continuousOn (E : Discrete) (t m : ℕ) {u θ : ℝ}
    (C : SpliceCertificate E.toSpatial E.descentDomain (E.phase t m) u θ) :
    ContinuousOn (E.phaseWeight t m) C.admissibleCurve.curve.trace :=
  (E.spectralProduct_holomorphic 0 t).continuousOn.mono (fun w hw => C.halfplane w hw) |>.div
    (rho_differentiable E.rate (m + 1)).continuous.continuousOn (fun w hw => C.rho_ne_zero _ w hw)

end CollisionTail
