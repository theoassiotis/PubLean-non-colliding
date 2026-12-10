module
public import Bernoulli.LocalDescentRegimes
public import Bernoulli.DescentCircleRegimes

/-! The exact piecewise parametrization of Corollary 2.9. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Set Filter
open scoped Topology ContDiff
namespace Splice

noncomputable def phi (R θ : ℝ) := R * Real.sin θ
noncomputable def extent (R θ : ℝ) := phi R θ / θ * Real.pi
noncomputable def speed (R θ : ℝ) := θ / phi R θ
noncomputable def center (f : ℂ → ℂ) (u R θ : ℝ) :=
  u + LocalDescent.correction f (u : ℂ) (phi R θ) - R * (1 - Real.cos θ)
noncomputable def red (f : ℂ → ℂ) (u R θ v : ℝ) : ℂ :=
  Descent.circle (center f u R θ) R (speed R θ * v)
noncomputable def curve (f : ℂ → ℂ) (u R θ v : ℝ) : ℂ :=
  if v ∈ Icc (-phi R θ) (phi R θ) then LocalDescent.curve f u v else red f u R θ v

theorem center_of_order (f : ℂ → ℂ) (u R θ : ℝ) (n : ℕ)
    (h : LocalDescent.oddOrder f (u : ℂ) = (n : ℕ∞)) :
    center f u R θ = u + LocalDescent.coefficient f (u : ℂ) n /
      ((2 * n).factorial : ℝ) * (R * Real.sin θ) ^ (2 * n) - R * (1 - Real.cos θ) := by
  rw [center, LocalDescent.correction_of_order f (u : ℂ) n h]
  rfl

theorem center_of_infinite_order (f : ℂ → ℂ) (u R θ : ℝ)
    (h : LocalDescent.oddOrder f (u : ℂ) = ⊤) :
    center f u R θ = u - R * (1 - Real.cos θ) := by
  simp only [center, LocalDescent.correction_of_infinite_order f (u : ℂ) h,
    Pi.zero_apply, add_zero]

theorem correction_even (f : ℂ → ℂ) (u : ℂ) (x : ℝ) :
    LocalDescent.correction f u (-x) = LocalDescent.correction f u x := by
  unfold LocalDescent.correction
  split_ifs <;> simp [Even.neg_pow (even_two_mul _)]

theorem phi_pos {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hπ : θ < Real.pi) : 0 < phi R θ :=
  mul_pos hR (Real.sin_pos_of_pos_of_lt_pi hθ hπ)

theorem speed_pos {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hπ : θ < Real.pi) : 0 < speed R θ :=
  div_pos hθ (phi_pos hR hθ hπ)

theorem speed_phi {R θ : ℝ} (h : phi R θ ≠ 0) : speed R θ * phi R θ = θ := by
  exact div_mul_cancel₀ θ h

theorem speed_extent {R θ : ℝ} (hθ : θ ≠ 0) (hφ : phi R θ ≠ 0) :
    speed R θ * extent R θ = Real.pi := by unfold speed extent; field_simp

theorem phi_lt_extent {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hπ : θ < Real.pi) :
    phi R θ < extent R θ := by
  dsimp [extent]
  have hp := phi_pos hR hθ hπ
  rw [div_mul_eq_mul_div]
  exact (lt_div_iff₀ hθ).mpr (by nlinarith)

theorem join_pos (f : ℂ → ℂ) (u R θ : ℝ) (hφ : phi R θ ≠ 0) :
    red f u R θ (phi R θ) = LocalDescent.curve f u (phi R θ) := by
  rw [red, speed_phi hφ]
  apply Complex.ext <;> simp only [Descent.circle_re, Descent.circle_im,
    LocalDescent.curve, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, center, phi] <;> ring

theorem join_neg (f : ℂ → ℂ) (u R θ : ℝ) (hφ : phi R θ ≠ 0) :
    red f u R θ (-phi R θ) = LocalDescent.curve f u (-phi R θ) := by
  rw [red, mul_neg, speed_phi hφ]
  apply Complex.ext <;> simp only [Descent.circle_re, Descent.circle_im, Real.cos_neg,
    Real.sin_neg, LocalDescent.curve, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    center, correction_even, phi] <;> ring

/-- A retained circular point cannot meet a point with small real part and
imaginary part between the splice heights. -/
theorem circle_separation (c R θ a d : ℝ) (z : ℂ) (hR : 0 < R)
    (hθ : 0 < θ) (hθπ : θ < Real.pi / 2) (ha : a ∈ Ico (-Real.pi) Real.pi)
    (hangle : θ < |a|) (hc : |c| < d) (hd : 2 * d < R)
    (hzr : z.re ≤ d) (hzi : |z.im| ≤ phi R θ) : Descent.circle c R a ≠ z := by
  intro heq
  have hr := congrArg Complex.re heq
  have hi := congrArg Complex.im heq
  simp only [Descent.circle_re] at hr
  simp only [Descent.circle_im] at hi
  have hca : 0 < Real.cos a := by
    have hc' := (abs_lt.mp hc).1
    nlinarith
  have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθπ⟩
  have hs : |Real.sin a| ≤ Real.sin θ := by
    rw [← hi, abs_mul, abs_of_pos hR] at hzi
    exact (mul_le_mul_iff_right₀ hR).mp hzi
  have hcos : Real.cos θ ≤ Real.cos a := by
    have hsq : (Real.sin a) ^ 2 ≤ (Real.sin θ) ^ 2 := by
      nlinarith [sq_abs (Real.sin a), abs_nonneg (Real.sin a),
        Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)]
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq θ]
  have habs : |a| ≤ Real.pi := abs_le.mpr ⟨ha.1, ha.2.le⟩
  have hcontra := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le habs hangle
  rw [Real.cos_abs] at hcontra
  linarith

end Splice
