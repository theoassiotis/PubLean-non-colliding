module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! A quantitative real zero theorem with uniqueness against complex competitors.
The proof uses the intermediate value theorem and a complex mean-value estimate. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Set

namespace QuantitativeRoot

/-- A first-order remainder estimate on a closed disk of any smaller radius. -/
theorem difference_bound (g g' : ℂ → ℂ) (r L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ z, ‖z‖ ≤ r → HasDerivAt g (g' z) z)
    (hb : ∀ z, ‖z‖ ≤ r → ‖g' z - 1‖ ≤ L * ‖z‖)
    (q : ℝ) (hq : q ≤ r) (x y : ℂ) (hx : ‖x‖ ≤ q) (hy : ‖y‖ ≤ q) :
    ‖g y - g x - (y - x)‖ ≤ L * q * ‖y - x‖ := by
  have hderiv (z : ℂ) (hz : z ∈ closedBall 0 q) :
      HasDerivWithinAt (fun w => g w - w) (g' z - 1) (closedBall 0 q) z := by
    have hn : ‖z‖ ≤ q := by simpa only [mem_closedBall_iff_norm, sub_zero] using hz
    exact ((hd z (hn.trans hq)).sub (hasDerivAt_id z)).hasDerivWithinAt
  have hbound (z : ℂ) (hz : z ∈ closedBall 0 q) : ‖g' z - 1‖ ≤ L * q := by
    have hn : ‖z‖ ≤ q := by simpa only [mem_closedBall_iff_norm, sub_zero] using hz
    exact (hb z (hn.trans hq)).trans (mul_le_mul_of_nonneg_left hn hL)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_closedBall (0 : ℂ) q)
    (show x ∈ closedBall 0 q by simpa only [mem_closedBall_iff_norm, sub_zero] using hx)
    (show y ∈ closedBall 0 q by simpa only [mem_closedBall_iff_norm, sub_zero] using hy)
  convert h using 1
  congr 1
  ring

theorem injectiveOn_disk (g g' : ℂ → ℂ) (r L : ℝ) (hL : 0 ≤ L)
    (hsmall : L * r ≤ 1 / 2)
    (hd : ∀ z, ‖z‖ ≤ r → HasDerivAt g (g' z) z)
    (hb : ∀ z, ‖z‖ ≤ r → ‖g' z - 1‖ ≤ L * ‖z‖) :
    Set.InjOn g (closedBall 0 r) := by
  intro x hx y hy hxy
  have hxn : ‖x‖ ≤ r := by simpa only [mem_closedBall_iff_norm, sub_zero] using hx
  have hyn : ‖y‖ ≤ r := by simpa only [mem_closedBall_iff_norm, sub_zero] using hy
  have h := difference_bound g g' r L hL hd hb r le_rfl x y hxn hyn
  rw [hxy, sub_self, zero_sub, norm_neg] at h
  have hh := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (y - x))
  have hz : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- A zero in the disk is at most twice the Newton displacement from the origin;
its error from that displacement is quadratic. -/
theorem root_estimates (g g' : ℂ → ℂ) (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hsmall : L * r ≤ 1 / 2)
    (hd : ∀ z, ‖z‖ ≤ r → HasDerivAt g (g' z) z)
    (hb : ∀ z, ‖z‖ ≤ r → ‖g' z - 1‖ ≤ L * ‖z‖)
    (u : ℂ) (hu : ‖u‖ ≤ r) (hz : g u = 0) :
    ‖u‖ ≤ 2 * ‖g 0‖ ∧ ‖u + g 0‖ ≤ 4 * L * ‖g 0‖ ^ 2 := by
  have hlin := difference_bound g g' r L hL hd hb r le_rfl 0 u
    (by simpa only [norm_zero] using hr) hu
  simp only [hz, zero_sub, sub_zero] at hlin
  rw [show -g 0 - u = -(u + g 0) by ring, norm_neg] at hlin
  have htriangle : ‖u‖ ≤ ‖u + g 0‖ + ‖g 0‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (u + g 0) (g 0)
  have hh := mul_le_mul_of_nonneg_right hsmall (norm_nonneg u)
  have hu' : ‖u‖ ≤ 2 * ‖g 0‖ := by nlinarith
  have hquad := difference_bound g g' r L hL hd hb ‖u‖ hu 0 u
    (by simp) le_rfl
  simp only [hz, zero_sub, sub_zero] at hquad
  rw [show -g 0 - u = -(u + g 0) by ring, norm_neg] at hquad
  constructor
  · exact hu'
  · have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu' 2) hL
    nlinarith

/-- A real zero exists, is unique in the complex disk, and has the stated
quadratic approximation. All constants are quantitative. -/
theorem exists_real_zero (g g' : ℂ → ℂ) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hsmall : L * r ≤ 1 / 2)
    (hd : ∀ z, ‖z‖ ≤ r → HasDerivAt g (g' z) z)
    (hb : ∀ z, ‖z‖ ≤ r → ‖g' z - 1‖ ≤ L * ‖z‖)
    (hreal : ∀ x : ℝ, |x| ≤ r → (g (x : ℂ)).im = 0)
    (hc : ‖g 0‖ ≤ r / 4) :
    ∃ u : ℝ, |u| ≤ r ∧ g (u : ℂ) = 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ r → g z = 0 → z = (u : ℂ)) ∧
      |u| ≤ 2 * ‖g 0‖ ∧ ‖(u : ℂ) + g 0‖ ≤ 4 * L * ‖g 0‖ ^ 2 := by
  have hends (x : ℝ) (hx : |x| ≤ r) :
      |(g (x : ℂ)).re - (g 0).re - x| ≤ r / 2 := by
    have h := difference_bound g g' r L hL hd hb r le_rfl 0 (x : ℂ)
      (by simpa only [norm_zero] using hr.le)
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx)
    have hre := (Complex.abs_re_le_norm (g (x : ℂ) - g 0 - ((x : ℂ) - 0))).trans h
    simp only [Complex.sub_re, Complex.ofReal_re, sub_zero] at hre
    rw [Complex.norm_real, Real.norm_eq_abs] at hre
    have ht := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs] at ht
    nlinarith
  have hleft := (abs_le.mp (hends (-r) (by rw [abs_neg, abs_of_pos hr]))).2
  have hright := (abs_le.mp (hends r (by rw [abs_of_pos hr]))).1
  have hzero := Complex.abs_re_le_norm (g 0)
  have hzero' := abs_le.mp hzero
  have hlo : (g ((-r : ℝ) : ℂ)).re ≤ 0 := by nlinarith
  have hhi : 0 ≤ (g (r : ℂ)).re := by nlinarith
  have hgc : ContinuousOn g (closedBall 0 r) := by
    intro z hz
    have hn : ‖z‖ ≤ r := by simpa only [mem_closedBall_iff_norm, sub_zero] using hz
    exact (hd z hn).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun x : ℝ => (g (x : ℂ)).re) (Icc (-r) r) := by
    have hm : MapsTo (fun x : ℝ => (x : ℂ)) (Icc (-r) r) (closedBall 0 r) := by
      intro x hx
      rw [mem_closedBall_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact hx
    have hc' := hgc.comp Complex.continuous_ofReal.continuousOn hm
    convert! Complex.continuous_re.comp_continuousOn hc' using 1
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc (by linarith : -r ≤ r) hcont ⟨hlo, hhi⟩
  have hur : |u| ≤ r := abs_le.mpr hu
  have hroot : g (u : ℂ) = 0 := by
    apply Complex.ext
    · exact hgu
    · exact hreal u hur
  have hun : ‖(u : ℂ)‖ ≤ r := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hur
  have hest := root_estimates g g' r L hr.le hL hsmall hd hb (u : ℂ) hun hroot
  refine ⟨u, hur, hroot, ?_, ?_, hest.2⟩
  · intro z hz hgz
    apply injectiveOn_disk g g' r L hL hsmall hd hb
      (by simpa only [mem_closedBall_iff_norm, sub_zero] using hz)
      (by simpa only [mem_closedBall_iff_norm, sub_zero] using hun)
    rw [hgz, hroot]
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hest.1

end QuantitativeRoot
