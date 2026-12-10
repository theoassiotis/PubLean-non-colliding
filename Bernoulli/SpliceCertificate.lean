module
public import Bernoulli.SpliceBounds
public import Bernoulli.SpliceTrace

/-! The full geometric, analytic, and winding certificate for Corollary 2.9. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology ContDiff NNReal
namespace Splice

theorem circle_inv_integral_outside (c a : ℂ) (R : ℝ) (hR : 0 ≤ R) (ha : R < ‖a - c‖) :
    (∮ z in C(c, R), (z - a)⁻¹) = 0 := by
  let r := (R + ‖a - c‖) / 2
  have hΓ : (Contour.circleCurve c R).trace ⊆ ball c r := by
    intro z hz
    have hs := Contour.circleCurve_trace_subset c R hR hz
    rw [mem_ball_iff_norm]
    have hn : ‖z - c‖ = R := mem_sphere_iff_norm.mp hs
    dsimp [r]
    linarith
  have hd : DifferentiableOn ℂ (fun z => (z - a)⁻¹) (ball c r) := by
    apply (differentiableOn_id.sub_const a).inv
    intro z hz heq
    change z - a = 0 at heq
    rw [sub_eq_zero.mp heq] at hz
    have hn : ‖a - c‖ < r := mem_ball_iff_norm.mp hz
    dsimp [r] at hn
    linarith
  rw [← Contour.circleCurve_integral]
  exact (Contour.circleCurve c R).integral_eq_zero_of_differentiableOn c r hΓ _ hd

end Splice
namespace CollisionTail

structure SpliceCertificate (E : Spatial) (Ω : Set ℂ) (f : ℂ → ℂ) (u θ : ℝ) : Prop where
  phi_pos : 0 < Splice.phi E.bounds.Rcircle θ
  descent : Descent.IsCurve (Ico (-Splice.extent E.bounds.Rcircle θ) (Splice.extent E.bounds.Rcircle θ))
    Ω f (Splice.curve f u E.bounds.Rcircle θ) 0
  base : Splice.curve f u E.bounds.Rcircle θ 0 = (u : ℂ)
  closed : Splice.curve f u E.bounds.Rcircle θ (Splice.extent E.bounds.Rcircle θ) =
    Splice.curve f u E.bounds.Rcircle θ (-Splice.extent E.bounds.Rcircle θ)
  trace_eq_source : (Splice.closedCurve f u E.bounds.Rcircle θ phi_pos.ne').trace =
    Splice.curve f u E.bounds.Rcircle θ '' Icc (-Splice.extent E.bounds.Rcircle θ) (Splice.extent E.bounds.Rcircle θ)
  halfplane : ∀ z ∈ (Splice.closedCurve f u E.bounds.Rcircle θ phi_pos.ne').trace, -E.bounds.U⁻¹ < z.re
  avoids_interval : ∀ v ∈ Icc E.bounds.L E.bounds.B₁,
    (v : ℂ) ∉ (Splice.closedCurve f u E.bounds.Rcircle θ phi_pos.ne').trace
  winding_interval : ∀ v ∈ Icc E.bounds.L E.bounds.B₁,
    (Splice.closedCurve f u E.bounds.Rcircle θ phi_pos.ne').windingIndex (v : ℂ) = 1
  winding_left : ∀ a : ℝ, a ≤ -E.bounds.U⁻¹ →
    (Splice.closedCurve f u E.bounds.Rcircle θ phi_pos.ne').windingIndex (a : ℂ) = 0

theorem SpliceAnalyticData.certificate (E : Spatial) (Ω : Set ℂ) (f : ℂ → ℂ)
    (A : SpliceAnalyticData E Ω f) (u M₁ M₂ ε θ : ℝ)
    (C : LocalCurveCertificate f (u : ℂ) M₁ M₂ ε)
    (D : Splice.SmallAngleData E.bounds f u θ ε) : SpliceCertificate E Ω f u θ := by
  let b := E.bounds
  let R := b.Rcircle
  let c := Splice.center f u R θ
  let ρ := b.spliceDisk
  have hR : 0 < R := b.Rcircle_pos
  have hπ : θ < Real.pi := by linarith [D.angle_lt, Real.pi_pos]
  have hρ : 0 < ρ := b.spliceDisk_pos
  have hρL : ρ ≤ b.L := (min_le_right _ _).trans (min_le_left _ _)
  have hρU : ρ ≤ b.U⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hρtwo : ρ ≤ b.Rtwo := min_le_left _ _
  have hc := A.circle c D.center_admissible
  have hcb := b.shift_bounds c D.center_admissible
  have hblueΩ (x : ℝ) (hx : x ∈ Icc (-Splice.phi R θ) (Splice.phi R θ)) :
      LocalDescent.curve f u x ∈ Ω := by
    have hh := (Complex.abs_re_le_norm _).trans_lt (D.blue_disk x hx)
    have hab := abs_lt.mp hh
    exact A.contains_strip _ (by linarith [hab.1]) (by linarith [hab.2])
  have hcircleΩ (a : ℝ) (ha : a ∈ Ioo (-Real.pi) Real.pi) : Descent.circle c R a ∈ Ω := by
    by_cases hz : a = 0
    · subst a
      simpa only [mem_preimage] using hc.descent.base.2
    · apply A.contains_nonreal
      rw [Descent.circle_im]
      exact mul_ne_zero hR.ne' ((Real.sin_eq_zero_iff_of_lt_of_lt ha.1 ha.2).not.mpr hz)
  have hlocalC1 : ContDiffOn ℝ 1 (Descent.height f (LocalDescent.curve f u))
      (Icc (-Splice.phi R θ) (Splice.phi R θ)) := by
    intro x hx
    have hsmall : LocalDescent.curve f u x ∈ ball 0 b.Rtwo := by
      rw [mem_ball_iff_norm, sub_zero]
      exact (D.blue_disk x hx).trans_le hρtwo
    have hlarge := PhaseFamily.small_mem_large b hsmall
    have hf : ContDiffAt ℂ 1 f (LocalDescent.curve f u x) :=
      (A.holomorphic.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hlarge)
    have hs : ContDiffAt ℝ 1 (Descent.height f (LocalDescent.curve f u)) x :=
      Complex.reCLM.contDiff.contDiffAt.comp x ((hf.restrict_scalars ℝ).comp x
        ((LocalDescent.curve_contDiff f u).of_le (by simp)).contDiffAt)
    exact hs.contDiffWithinAt
  have hredC1 (x : ℝ) (_hx : x ∈ Ico (-Splice.extent R θ) (Splice.extent R θ))
      (hxΩ : Splice.red f u R θ x ∈ Ω) : ContDiffAt ℝ 1 (Descent.height f (Splice.red f u R θ)) x := by
    convert! (A.circleC1 c (Splice.speed R θ * x) hxΩ).comp x
      (show ContDiffAt ℝ 1 (fun y => Splice.speed R θ * y) x by fun_prop) using 1
  have hinj := Splice.curve_injective f u R θ (3 * b.spliceGap) hR D.angle_pos D.angle_lt
    D.center_small (by nlinarith [D.gap_radius]) (fun x hx => (Complex.re_le_norm _).trans
      ((D.blue_small x hx).le.trans (by linarith [b.spliceGap_pos])))
  have hdes := Splice.curve_isCurve f u R θ ε Ω hR D.angle_pos hπ D.phi_lt C.descent hc.descent
    D.blue_ball hblueΩ hcircleΩ hlocalC1 hredC1 hinj
  have hinside (v : ℝ) (hv : v ∈ Icc b.L b.B₁) : (v : ℂ) ∈ ball ((c + R : ℝ) : ℂ) R := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hv.1, hv.2, hcb.1, hcb.2.2.1]
  have hcircleavoid (v : ℝ) (hv : v ∈ Icc b.L b.B₁) (x : ℝ) : Descent.circle c R x ≠ (v : ℂ) := by
    intro heq
    have hs := Descent.circle_mem_sphere c R x hR.le
    rw [heq] at hs
    exact Set.disjoint_left.mp sphere_disjoint_ball hs (hinside v hv)
  have htrace := Splice.closedCurve_trace f u R θ hR D.angle_pos hπ
  refine ⟨D.phi_pos, hdes, ?_, Splice.curve_endpoints f u R θ hR D.angle_pos hπ,
    Splice.trace_eq_source f u R θ hR D.angle_pos hπ, ?_, ?_, ?_, ?_⟩
  · have hzero : (0 : ℝ) ∈ Icc (-Splice.phi R θ) (Splice.phi R θ) := ⟨by linarith [D.phi_pos], D.phi_pos.le⟩
    change (if 0 ∈ Icc (-Splice.phi R θ) (Splice.phi R θ) then LocalDescent.curve f u 0 else Splice.red f u R θ 0) = _
    rw [ite_eq_left hzero]
    exact LocalDescent.curve_zero f u C.critical
  · intro z hz
    rw [htrace] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨a, _, rfl⟩
    · have hh := (Complex.abs_re_le_norm _).trans_lt (D.blue_disk x hx)
      have hab := (abs_lt.mp hh).1
      linarith
    · rw [Descent.circle_re]
      have hh : 0 ≤ R * (1 - Real.cos a) := mul_nonneg hR.le (by linarith [Real.cos_le_one a])
      linarith [hcb.2.1]
  · intro v hv hz
    rw [htrace] at hz
    rcases hz with ⟨x, hx, heq⟩ | ⟨a, _, heq⟩
    · have hn := D.blue_disk x hx
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (b.L_pos.trans_le hv.1)] at hn
      linarith [hv.1]
    · exact hcircleavoid v hv a heq
  · intro v hv
    have hvρ : ρ ≤ ‖(v : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (b.L_pos.trans_le hv.1)]
      exact hρL.trans hv.1
    rw [Contour.ClosedCurve.windingIndex,
      Splice.integral_eq_circle f u R θ ρ D.phi_pos D.angle_pos hρ (v : ℂ) hvρ
        D.blue_disk D.short_disk (hcircleavoid v hv),
      circleIntegral.integral_sub_inv_of_mem_ball (hinside v hv), div_self Contour.two_pi_I_ne_zero]
  · intro a ha
    have hleft : a < c := by linarith [hcb.2.1]
    have hdist : R < ‖(a : ℂ) - ((c + R : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hh := neg_le_abs (a - (c + R))
      linarith
    have havoid (x : ℝ) : Descent.circle c R x ≠ (a : ℂ) := by
      intro heq
      have hh := Descent.circle_mem_sphere c R x hR.le
      rw [heq, mem_sphere_iff_norm] at hh
      linarith
    have haρ : ρ ≤ ‖(a : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hh := neg_le_abs a
      linarith
    rw [Contour.ClosedCurve.windingIndex,
      Splice.integral_eq_circle f u R θ ρ D.phi_pos D.angle_pos hρ (a : ℂ) haρ
        D.blue_disk D.short_disk havoid,
      Splice.circle_inv_integral_outside _ _ R hR.le hdist, zero_div]

end CollisionTail
