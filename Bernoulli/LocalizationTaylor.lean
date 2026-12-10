module
public import Bernoulli.LocalizationBoundaries

/-! Real Chernoff parameters and uniform quadratic phase control. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology
namespace CollisionTail

theorem PhaseFamily.linear_remainder {T : Type} {S : ScaleData T} {clock : T → ℝ}
    (F : PhaseFamily S clock) (t : T) (m : ℕ) (H w : ℝ) (hH : 0 ≤ H)
    (hw : |w| < S.spatial.bounds.Rtwo) (hzero : F.phase t m 0 = 0)
    (hbound : ∀ z ∈ ball 0 S.spatial.bounds.Rtwo, ‖iteratedDeriv 2 (F.phase t m) z‖ ≤ H * S.sigma t ^ 2) :
    (F.phase t m (w : ℂ)).re ≤ S.slope t m * w + H * S.sigma t ^ 2 * w ^ 2 := by
  let R := S.spatial.bounds.Rtwo
  have hD : closedBall (0 : ℂ) ‖(w : ℂ) - 0‖ ⊆ ball 0 R := by
    intro z hz
    rw [mem_closedBall_iff_norm, sub_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hz
    rw [mem_ball_iff_norm, sub_zero]
    exact hz.trans_lt hw
  have hdf (z : ℂ) (hz : z ∈ ball 0 R) : HasDerivAt (F.phase t m) (F.jet t m 0 z) z := by
    have hl := PhaseFamily.small_mem_large S.spatial.bounds hz
    have hd := (F.holomorphic t m z hl).differentiableAt (isOpen_ball.mem_nhds hl)
    simpa only [← F.iterated t m 0 z hl, Nat.zero_add, iteratedDeriv_one] using hd.hasDerivAt
  have hder (z : ℂ) (hz : z ∈ ball 0 R) :
      HasDerivAt (F.jet t m 0) (F.jet t m 1 z) z :=
    F.jet_derivative t m 0 z (PhaseFamily.small_mem_large _ hz)
  have hb (z : ℂ) (hz : z ∈ ball 0 R) : ‖F.jet t m 1 z‖ ≤ H * S.sigma t ^ 2 := by
    rw [← F.iterated t m 1 z (PhaseFamily.small_mem_large _ hz)]
    exact hbound z hz
  have hh := LocalDescent.first_remainder (F.phase t m) (F.jet t m 0) (F.jet t m 1)
    (ball 0 R) 0 (w : ℂ) (H * S.sigma t ^ 2) (by positivity) hD hdf hder hb hzero
  rw [F.slope] at hh
  simp only [sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hh
  have hr := (Complex.abs_re_le_norm _).trans hh
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hr
  have hu := (abs_le.mp hr).2
  linarith

theorem chernoff_quadratic_upper (f : ℝ → ℝ) (slope γ σ A H a : ℝ)
    (hA : 0 < A) (ha : 0 < a) (hγ : 0 < γ) (hHa : H * a = A / 2)
    (hslope : A * γ * σ ^ 2 ≤ slope) (hscale : σ ≤ γ ^ 2 * σ ^ 2)
    (hrem : f (-a * γ) ≤ slope * (-a * γ) + H * σ ^ 2 * (-a * γ) ^ 2) :
    f (-a * γ) ≤ -(A * a / 2) * σ := by
  have hs := mul_le_mul_of_nonpos_right hslope (show -a * γ ≤ 0 by nlinarith)
  have he : (A * γ * σ ^ 2) * (-a * γ) + H * σ ^ 2 * (-a * γ) ^ 2 =
      -(A * a / 2) * (γ ^ 2 * σ ^ 2) := by
    calc
      _ = (-A * a + (H * a) * a) * (γ ^ 2 * σ ^ 2) := by ring
      _ = _ := by rw [hHa]; ring
  have ht := mul_le_mul_of_nonpos_left hscale (show -(A * a / 2) ≤ 0 by nlinarith)
  linarith

theorem chernoff_quadratic_lower (f : ℝ → ℝ) (slope γ σ A H a : ℝ)
    (hA : 0 < A) (ha : 0 < a) (hγ : 0 < γ) (hHa : H * a = A / 2)
    (hslope : slope ≤ -A * γ * σ ^ 2) (hscale : σ ≤ γ ^ 2 * σ ^ 2)
    (hrem : f (a * γ) ≤ slope * (a * γ) + H * σ ^ 2 * (a * γ) ^ 2) :
    f (a * γ) ≤ -(A * a / 2) * σ := by
  have hs := mul_le_mul_of_nonneg_right hslope (show 0 ≤ a * γ by positivity)
  have he : (-A * γ * σ ^ 2) * (a * γ) + H * σ ^ 2 * (a * γ) ^ 2 =
      -(A * a / 2) * (γ ^ 2 * σ ^ 2) := by
    calc
      _ = (-A * a + (H * a) * a) * (γ ^ 2 * σ ^ 2) := by ring
      _ = _ := by rw [hHa]; ring
  have ht := mul_le_mul_of_nonpos_left hscale (show -(A * a / 2) ≤ 0 by nlinarith)
  linarith

end CollisionTail
