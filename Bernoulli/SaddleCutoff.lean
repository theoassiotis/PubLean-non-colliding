module
public import Bernoulli.SaddleProperties
public import Bernoulli.EndpointRegimes

/-! The curvature cutoff and pointwise decay on the whole complementary contour. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology
namespace Saddle

noncomputable def cutoff (b : ℝ) : ℝ := b ^ (-(1 / 3 : ℝ))
noncomputable def decayConstant : ℝ := 1 / (4 * (2 : ℝ) ^ (1 / 3 : ℝ))

theorem cutoff_pos (b : ℝ) (hb : 0 < b) : 0 < cutoff b := Real.rpow_pos_of_pos hb _

theorem cutoff_cube (b : ℝ) (hb : 0 < b) : b * cutoff b ^ 3 = 1 := by
  have heq : cutoff b ^ 3 = b ^ (-1 : ℝ) := by
    rw [cutoff, ← Real.rpow_mul_natCast hb.le]
    norm_num
  rw [heq, Real.rpow_neg_one, mul_inv_cancel₀ hb.ne']

theorem cutoff_quadratic (b : ℝ) (hb : 0 < b) : b * cutoff b ^ 2 = b ^ (1 / 3 : ℝ) := by
  have heq : cutoff b ^ 2 = b ^ (-(2 / 3 : ℝ)) := by
    rw [cutoff, ← Real.rpow_mul_natCast hb.le]
    norm_num
  calc
    b * cutoff b ^ 2 = b ^ (1 : ℝ) * b ^ (-(2 / 3 : ℝ)) := by rw [heq, Real.rpow_one]
    _ = b ^ ((1 : ℝ) + -(2 / 3 : ℝ)) := (Real.rpow_add hb _ _).symm
    _ = _ := by norm_num

theorem cutoff_le (b σ : ℝ) (hσ : 0 < σ) (hb : σ ^ 2 / 2 ≤ b) :
    cutoff b ≤ (σ ^ 2 / 2) ^ (-(1 / 3 : ℝ)) := by
  apply Real.rpow_le_rpow_of_nonpos (by positivity) hb
  norm_num

theorem decayConstant_pos : 0 < decayConstant := by unfold decayConstant; positivity

theorem curvature_decay (b σ : ℝ) (hσ : 0 < σ) (hb : σ ^ 2 / 2 ≤ b) :
    decayConstant * σ ^ (2 / 3 : ℝ) ≤ b ^ (1 / 3 : ℝ) / 4 := by
  have hh := Real.rpow_le_rpow (show 0 ≤ σ ^ 2 / 2 by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast_mul hσ.le] at hh
  norm_num at hh
  calc
    decayConstant * σ ^ (2 / 3 : ℝ) = (σ ^ (2 / 3 : ℝ) / (2 : ℝ) ^ (1 / 3 : ℝ)) / 4 := by
      dsimp [decayConstant]
      ring
    _ ≤ b ^ (1 / 3 : ℝ) / 4 := div_le_div_of_nonneg_right hh (by norm_num)

/-- A cubic phase remainder gives the explicit negative quadratic term at
both local cutoff points. -/
theorem endpoint_decay (f : ℂ → ℂ) (u b Q r : ℝ) (hb : 0 < b) (_hQ : 0 ≤ Q)
    (hδr : cutoff b ≤ r) (hδQ : Q * cutoff b ≤ 1 / 4)
    (hrem : ∀ θ : ℝ, |θ| ≤ r →
      ‖f (LocalDescent.curve f u θ) - f (u : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2 / 2‖ ≤ Q * b * |θ| ^ 3)
    (θ : ℝ) (hθ : |θ| = cutoff b) :
    (f (LocalDescent.curve f u θ)).re ≤ (f (u : ℂ)).re - b ^ (1 / 3 : ℝ) / 4 := by
  have hh := (Complex.abs_re_le_norm _).trans (hrem θ (hθ.le.trans hδr))
  have hre := (abs_le.mp hh).2
  have hre0 : ((b : ℂ) * (θ : ℂ) ^ 2 / 2).re = b * θ ^ 2 / 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    rfl
  simp only [Complex.add_re, Complex.sub_re, hre0] at hre
  have hθsq : θ ^ 2 = cutoff b ^ 2 := by rw [← sq_abs θ, hθ]

  have hmul := mul_le_mul_of_nonneg_right hδQ (show 0 ≤ b * cutoff b ^ 2 by positivity)
  rw [hθ, hθsq] at hre
  have hquad := cutoff_quadratic b hb
  nlinarith

end Saddle
