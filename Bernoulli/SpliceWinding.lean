module
public import Bernoulli.SpliceSegments

/-! Winding is preserved by replacing the small arc: the difference is an
actual two-piece closed curve in a pole-free disk, so its integral vanishes. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set MeasureTheory
open scoped Topology
namespace Splice

noncomputable def backSegment (c R θ t : ℝ) : ℂ := Descent.circle c R ((2 * θ) * t - θ)
noncomputable def backVelocity (c R θ t : ℝ) : ℂ :=
  ((2 * θ : ℝ) : ℂ) * circleVelocity c R ((2 * θ) * t - θ)
theorem back_hasDerivAt (c R θ t : ℝ) :
    HasDerivAt (backSegment c R θ) (backVelocity c R θ t) t := by
  convert! (circle_hasDerivAt c R _).scomp t
    (((hasDerivAt_id t).const_mul (2 * θ)).sub_const θ) using 1
  simp [backVelocity, Complex.real_smul]
theorem backVelocity_continuous (c R θ : ℝ) : Continuous (backVelocity c R θ) :=
  continuous_const.mul ((circleVelocity_continuous c R).comp (by fun_prop))

theorem replacement_joins (f : ℂ → ℂ) (u R θ : ℝ) (hφ : phi R θ ≠ 0) :
    blueSegment f u R θ 1 = backSegment (center f u R θ) R θ 0 ∧
    backSegment (center f u R θ) R θ 1 = blueSegment f u R θ 0 := by
  constructor
  · have h := (blue_short_joins f u R θ hφ).1
    simpa only [longSegment, backSegment, mul_zero, zero_sub] using h
  · have harg : 2 * θ * 1 - θ = θ := by ring
    simp only [backSegment, harg, blueSegment, mul_zero, zero_add]
    simpa only [red, speed_phi hφ] using join_pos f u R θ hφ

noncomputable def replacementLoop (f : ℂ → ℂ) (u R θ : ℝ) (hφ : phi R θ ≠ 0) : Contour.ClosedCurve :=
  Contour.twoPiece (blueSegment f u R θ) (backSegment (center f u R θ) R θ)
    (blueVelocity f u R θ) (backVelocity (center f u R θ) R θ)
    (blue_hasDerivAt f u R θ) (back_hasDerivAt (center f u R θ) R θ)
    (blueVelocity_continuous f u R θ) (backVelocity_continuous (center f u R θ) R θ)
    (replacement_joins f u R θ hφ).1 (replacement_joins f u R θ hφ).2

theorem closedCurve_integral (f : ℂ → ℂ) (u R θ : ℝ) (hφ : phi R θ ≠ 0) (F : ℂ → ℂ) :
    (closedCurve f u R θ hφ).integral F =
      (∫ x in phi R θ..-phi R θ, LocalDescent.velocity f u x * F (LocalDescent.curve f u x)) +
      (∫ a in -θ..θ - 2 * Real.pi, circleVelocity (center f u R θ) R a * F (Descent.circle (center f u R θ) R a)) := by
  rw [closedCurve, Contour.twoPiece_integral]
  have h₁ := Contour.affine_segment_integral (LocalDescent.curve f u) (LocalDescent.velocity f u)
    (phi R θ) (-phi R θ) F
  have h₂ := Contour.affine_segment_integral (Descent.circle (center f u R θ) R)
    (circleVelocity (center f u R θ) R) (-θ) (θ - 2 * Real.pi) F
  have ha : -phi R θ - phi R θ = -2 * phi R θ := by ring
  have hb : θ - 2 * Real.pi - -θ = 2 * θ - 2 * Real.pi := by ring
  simpa only [ha, hb, ← sub_eq_add_neg, blueSegment, blueVelocity, longSegment, longVelocity]
    using congrArg₂ (· + ·) h₁ h₂

theorem blue_integral_eq_short (f : ℂ → ℂ) (u R θ ρ : ℝ) (hφ : 0 < phi R θ)
    (hθ : 0 < θ) (_hρ : 0 < ρ) (a : ℂ) (ha : ρ ≤ ‖a‖)
    (hblue : ∀ x ∈ Icc (-phi R θ) (phi R θ), ‖LocalDescent.curve f u x‖ < ρ)
    (hshort : ∀ x ∈ Icc (-θ) θ, ‖Descent.circle (center f u R θ) R x‖ < ρ) :
    (∫ x in phi R θ..-phi R θ, LocalDescent.velocity f u x * (LocalDescent.curve f u x - a)⁻¹) =
      ∫ x in θ..-θ, circleVelocity (center f u R θ) R x * (Descent.circle (center f u R θ) R x - a)⁻¹ := by
  let Γ := replacementLoop f u R θ hφ.ne'
  have hΓ : Γ.trace ⊆ ball 0 ρ := by
    intro z hz
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hz
    change t ∈ Icc (0 : ℝ) 1 at ht
    fin_cases i
    · change blueSegment f u R θ t ∈ ball 0 ρ
      rw [mem_ball_iff_norm, sub_zero]
      apply hblue
      constructor <;> nlinarith [ht.1, ht.2]
    · change backSegment (center f u R θ) R θ t ∈ ball 0 ρ
      rw [mem_ball_iff_norm, sub_zero]
      apply hshort
      constructor <;> nlinarith [ht.1, ht.2]
  have hf : DifferentiableOn ℂ (fun z => (z - a)⁻¹) (ball 0 ρ) := by
    apply (differentiableOn_id.sub_const a).inv
    intro z hz heq
    have hnorm : ‖z‖ < ρ := by simpa only [mem_ball_iff_norm, sub_zero] using hz
    change z - a = 0 at heq
    rw [sub_eq_zero.mp heq] at hnorm
    linarith
  have hz := Γ.integral_eq_zero_of_differentiableOn 0 ρ hΓ _ hf
  rw [show Γ = replacementLoop f u R θ hφ.ne' from rfl, replacementLoop, Contour.twoPiece_integral] at hz
  have h₁ := Contour.affine_segment_integral (LocalDescent.curve f u) (LocalDescent.velocity f u)
    (phi R θ) (-phi R θ) (fun z => (z - a)⁻¹)
  have h₂ := Contour.affine_segment_integral (Descent.circle (center f u R θ) R)
    (circleVelocity (center f u R θ) R) (-θ) θ (fun z => (z - a)⁻¹)
  have harg₁ : -phi R θ - phi R θ = -2 * phi R θ := by ring
  have harg₂ : θ - -θ = 2 * θ := by ring
  simp only [harg₁, harg₂, ← sub_eq_add_neg] at h₁ h₂
  change (∫ t in (0 : ℝ)..1, ((-2 * phi R θ : ℝ) : ℂ) * LocalDescent.velocity f u
    ((-2 * phi R θ) * t + phi R θ) * (LocalDescent.curve f u ((-2 * phi R θ) * t + phi R θ) - a)⁻¹) +
    (∫ t in (0 : ℝ)..1, ((2 * θ : ℝ) : ℂ) * circleVelocity (center f u R θ) R
    (2 * θ * t - θ) * (Descent.circle (center f u R θ) R (2 * θ * t - θ) - a)⁻¹) = 0 at hz
  rw [h₁, h₂] at hz
  have hneg : (∫ x in θ..-θ, circleVelocity (center f u R θ) R x *
      (Descent.circle (center f u R θ) R x - a)⁻¹) =
      -(∫ x in -θ..θ, circleVelocity (center f u R θ) R x *
        (Descent.circle (center f u R θ) R x - a)⁻¹) := intervalIntegral.integral_symm _ _
  rw [hneg]
  linear_combination hz

theorem circleVelocity_eq (c R x : ℝ) :
    circleVelocity c R x = -(circleMap 0 R (Real.pi - x) * I) := by
  apply Complex.ext <;> simp [circleVelocity, circleMap_zero_re, circleMap_zero_im,
    Real.cos_pi_sub, Real.sin_pi_sub, -Complex.ofReal_sin, -Complex.ofReal_cos]

theorem circle_full_integral (c R θ : ℝ) (F : ℂ → ℂ) :
    (∫ x in θ..θ - 2 * Real.pi, circleVelocity c R x * F (Descent.circle c R x)) =
      ∮ z in C(((c + R : ℝ) : ℂ), R), F z := by
  let H := fun x => (circleMap 0 R x * I) * F (circleMap ((c + R : ℝ) : ℂ) R x)
  have hper : Function.Periodic H (2 * Real.pi) := by
    intro x
    dsimp [H]
    rw [(periodic_circleMap 0 R) x, (periodic_circleMap ((c + R : ℝ) : ℂ) R) x]
  simp only [circleVelocity_eq, Descent.circle_eq_angle, neg_mul, intervalIntegral.integral_neg]
  change -(∫ x in θ..θ - 2 * Real.pi, H (Real.pi - x)) = _
  rw [intervalIntegral.integral_comp_sub_left, ← intervalIntegral.integral_symm]
  have hend : Real.pi - (θ - 2 * Real.pi) = (Real.pi - θ) + 2 * Real.pi := by ring
  rw [hend]
  have h := hper.intervalIntegral_add_eq (Real.pi - θ) 0
  simpa only [H, zero_add, circleIntegral, deriv_circleMap, smul_eq_mul] using h

theorem integral_eq_circle (f : ℂ → ℂ) (u R θ ρ : ℝ) (hφ : 0 < phi R θ)
    (hθ : 0 < θ) (hρ : 0 < ρ) (a : ℂ) (ha : ρ ≤ ‖a‖)
    (hblue : ∀ x ∈ Icc (-phi R θ) (phi R θ), ‖LocalDescent.curve f u x‖ < ρ)
    (hshort : ∀ x ∈ Icc (-θ) θ, ‖Descent.circle (center f u R θ) R x‖ < ρ)
    (havoid : ∀ x, Descent.circle (center f u R θ) R x ≠ a) :
    (closedCurve f u R θ hφ.ne').integral (fun z => (z - a)⁻¹) =
      ∮ z in C(((center f u R θ + R : ℝ) : ℂ), R), (z - a)⁻¹ := by
  rw [closedCurve_integral, blue_integral_eq_short f u R θ ρ hφ hθ hρ a ha hblue hshort]
  have hc : Continuous (fun x => circleVelocity (center f u R θ) R x *
      (Descent.circle (center f u R θ) R x - a)⁻¹) :=
    (circleVelocity_continuous _ _).mul
      (((Descent.circle_contDiff _ _).continuous.sub continuous_const).inv₀ (fun x => sub_ne_zero.mpr (havoid x)))
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  exact circle_full_integral (center f u R θ) R θ (fun z => (z - a)⁻¹)

end Splice
