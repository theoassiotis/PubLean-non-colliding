module

public import Bernoulli.ContourKernel
public import Bernoulli.CurveComparison

/-! Deformation of the characteristic-polynomial contour transform to arbitrary
closed piecewise C1 winding-one curves in the permitted half-plane. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Set Inhomogeneous

namespace Contour

noncomputable def ClosedCurve.kernel (Γ : ClosedCurve) (rate : ℕ → ℝ)
    (f : ℂ → ℂ) (x y : ℕ) : ℂ :=
  -(rate y : ℂ)⁻¹ * (2 * Real.pi * I)⁻¹ *
    Γ.integral (fun w => rho rate x w / rho rate (y + 1) w * f w)

theorem ClosedCurve.kernel_paper (Γ : ClosedCurve) (rate : ℕ → ℝ)
    (f : ℂ → ℂ) (x y : ℕ) :
    Γ.kernel rate f x y = -1 / ((rate y : ℂ) * 2 * Real.pi * I) *
      Γ.integral (fun w => rho rate x w * (f w / rho rate (y + 1) w)) := by
  unfold kernel
  have heq : (fun w => rho rate x w / rho rate (y + 1) w * f w) =
      fun w => rho rate x w * (f w / rho rate (y + 1) w) := by
    funext w
    ring
  rw [heq]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Contour deformation for the kernel (15), with positive enclosure expressed by
the standard winding index. This theorem concerns actual line integrals and
requires no assumed Cauchy formula for the transition integrand. -/
theorem ClosedCurve.kernel_eq_circle (Γ : ClosedCurve) (rate : ℕ → ℝ)
    (hr : ∀ k, rate k ≠ 0) (C : RateCircle rate) (a : ℝ)
    (hC : ∀ w ∈ closedBall C.center C.radius, a < w.re)
    (hΓ : ∀ w ∈ Γ.trace, a < w.re)
    (havoid : ∀ k, (rate k : ℂ) ∉ Γ.trace)
    (hwind : ∀ k, Γ.windingIndex (rate k : ℂ) = 1)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f {w | a < w.re}) (x y : ℕ) :
    Γ.kernel rate f x y = Contour.kernel rate C f x y := by
  classical
  let K := Γ.trace ∪ closedBall C.center C.radius
  have hK : IsCompact K := Γ.trace_compact.union (isCompact_closedBall _ _)
  have hne : K.Nonempty := ⟨C.center, Or.inr (mem_closedBall_self C.radius_pos.le)⟩
  have hKhalf : ∀ w ∈ K, a < w.re := by
    intro w hw
    rcases hw with hw | hw
    · exact hΓ w hw
    · exact hC w hw
  obtain ⟨d, S, _, hKB, hBhalf⟩ := compact_halfplane_disk K hK hne a hKhalf
  have hΓB : Γ.trace ⊆ ball (d : ℂ) S := fun _ hw => hKB (Or.inl hw)
  have hCB : closedBall C.center C.radius ⊆ ball (d : ℂ) S := fun _ hw => hKB (Or.inr hw)
  have hfB : DifferentiableOn ℂ f (ball (d : ℂ) S) :=
    hf.mono (fun w hw => hBhalf w (ball_subset_closedBall hw))
  unfold ClosedCurve.kernel Contour.kernel
  congr 1
  by_cases hxy : x ≤ y
  · let n := y + 1 - x
    let l := List.ofFn (fun k : Fin n => (rate (x + k) : ℂ))
    let q : ℂ := ∏ k : Fin n, -(rate (x + k) : ℂ)
    have hl : ∀ b ∈ l, b ∈ ball C.center C.radius := by
      intro b hb
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
      exact C.rate_inside _
    have hav : ∀ b ∈ l, b ∉ Γ.trace := by
      intro b hb
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
      exact havoid _
    have hwi : ∀ b ∈ l, Γ.windingIndex b = 1 := by
      intro b hb
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
      exact hwind _
    have ratio (w : ℂ) (hw : ∀ k, w ≠ (rate k : ℂ)) :
        rho rate x w / rho rate (y + 1) w = q * poleProduct l w := by
      have heq : y + 1 = x + n := by dsimp [n]; omega
      conv_lhs => rw [heq, rho_add]
      rw [div_mul_cancel_left₀ (Inhomogeneous.rho_ne_zero rate x w hr hw), shifted_rho_inv rate hr]
    have hiΓ : Γ.integral (fun w => rho rate x w / rho rate (y + 1) w * f w) =
        q * Γ.integral (fun w => poleProduct l w * f w) := by
      rw [← Γ.integral_const_mul]
      apply Γ.integral_congr
      intro w hw
      dsimp only
      rw [ratio w (fun k => ne_of_mem_of_not_mem hw (havoid k))]
      ring
    have hiC : (∮ w in C(C.center, C.radius), rho rate x w / rho rate (y + 1) w * f w) =
        q * ∮ w in C(C.center, C.radius), poleProduct l w * f w := by
      rw [← circleIntegral.integral_const_mul]
      apply circleIntegral.integral_congr C.radius_pos.le
      intro w hw
      dsimp only
      rw [ratio w (C.ne_rate hw)]
      ring
    rw [hiΓ, hiC, Γ.integral_rational_eq_circle C.center (d : ℂ) C.radius S C.radius_pos.le
      hΓB hCB l hl hav hwi f hfB]
  · have hyx : y + 1 ≤ x := by omega
    let g (w : ℂ) := rho (fun k => rate (y + 1 + k)) (x - (y + 1)) w * f w
    have hg : DifferentiableOn ℂ g (ball (d : ℂ) S) :=
      (rho_differentiable _ _).differentiableOn.mul hfB
    have ratio (w : ℂ) (hw : ∀ k, w ≠ (rate k : ℂ)) :
        rho rate x w / rho rate (y + 1) w * f w = g w := by
      have heq : x = y + 1 + (x - (y + 1)) := by omega
      conv_lhs => rw [heq, rho_add]
      rw [mul_div_cancel_left₀ _ (Inhomogeneous.rho_ne_zero rate (y + 1) w hr hw)]
    have hiΓ : Γ.integral (fun w => rho rate x w / rho rate (y + 1) w * f w) = Γ.integral g :=
      Γ.integral_congr (fun w hw => ratio w (fun k => ne_of_mem_of_not_mem hw (havoid k)))
    have hiC : (∮ w in C(C.center, C.radius), rho rate x w / rho rate (y + 1) w * f w) =
        ∮ w in C(C.center, C.radius), g w :=
      circleIntegral.integral_congr C.radius_pos.le (fun w hw => ratio w (C.ne_rate hw))
    rw [hiΓ, hiC, Γ.integral_eq_zero_of_differentiableOn (d : ℂ) S hΓB g hg]
    exact ((hg.mono (closure_ball_subset_closedBall.trans hCB)).diffContOnCl.circleIntegral_eq_zero
      C.radius_pos.le).symm

end Contour
