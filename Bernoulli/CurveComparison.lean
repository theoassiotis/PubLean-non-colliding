module

public import Bernoulli.CurvePoles
public import Bernoulli.HalfplaneDisk

/-! Comparing actual contour integrals by divided differences. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Set

namespace Contour

/-- Divided differences remove one denominator, including at repeated poles. -/
private theorem pole_decomposition (f : ℂ → ℂ) (a : ℂ) (l : List ℂ) (z : ℂ) (hz : z ≠ a) :
    poleProduct (a :: l) z * f z =
      poleProduct l z * dslope f a z + f a * poleProduct (a :: l) z := by
  rw [dslope_of_ne f hz]
  simp only [slope, smul_eq_mul, poleProduct_cons, vsub_eq_sub]
  ring

/-- The integral of a holomorphic numerator divided by finitely many linear factors
is determined by winding one around its poles. The comparison works for repeated poles. -/
theorem ClosedCurve.integral_rational_eq_circle (Γ : ClosedCurve)
    (c d : ℂ) (R S : ℝ) (hR : 0 ≤ R)
    (hΓ : Γ.trace ⊆ ball d S) (hC : closedBall c R ⊆ ball d S)
    (l : List ℂ) (hl : ∀ a ∈ l, a ∈ ball c R)
    (havoid : ∀ a ∈ l, a ∉ Γ.trace) (hwind : ∀ a ∈ l, Γ.windingIndex a = 1)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball d S)) :
    Γ.integral (fun z => poleProduct l z * f z) =
      ∮ z in C(c, R), poleProduct l z * f z := by
  induction l generalizing f with
  | nil =>
    simp only [poleProduct_nil, one_mul]
    rw [Γ.integral_eq_zero_of_differentiableOn d S hΓ f hf]
    exact ((hf.mono (hC.trans' closure_ball_subset_closedBall)).diffContOnCl.circleIntegral_eq_zero hR).symm
  | cons a l ih =>
    have haC : a ∈ ball c R := hl a (by simp)
    have haS : a ∈ ball d S := hC (ball_subset_closedBall haC)
    have haΓ : a ∉ Γ.trace := havoid a (by simp)
    have hlt : ∀ b ∈ l, b ∈ ball c R := fun b hb => hl b (by simp [hb])
    have havt : ∀ b ∈ l, b ∉ Γ.trace := fun b hb => havoid b (by simp [hb])
    have hwit : ∀ b ∈ l, Γ.windingIndex b = 1 := fun b hb => hwind b (by simp [hb])
    let g := dslope f a
    have hg : DifferentiableOn ℂ g (ball d S) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds haS)).mpr hf
    have hpΓ := Γ.poleProduct_continuousOn l havt
    have hpaΓ := Γ.poleProduct_continuousOn (a :: l) havoid
    have hpgΓ : ContinuousOn (fun z => poleProduct l z * g z) Γ.trace :=
      hpΓ.mul (hg.continuousOn.mono hΓ)
    have hconstΓ : ContinuousOn (fun z => f a * poleProduct (a :: l) z) Γ.trace :=
      continuousOn_const.mul hpaΓ
    have hpC := _root_.Contour.poleProduct_continuousOn l c R hlt
    have hpaC := _root_.Contour.poleProduct_continuousOn (a :: l) c R hl
    have hpgC : CircleIntegrable (fun z => poleProduct l z * g z) c R :=
      (hpC.mul (hg.continuousOn.mono (sphere_subset_closedBall.trans hC))).circleIntegrable hR
    have hconstC : CircleIntegrable (fun z => f a * poleProduct (a :: l) z) c R :=
      (continuousOn_const.mul hpaC).circleIntegrable hR
    have hdΓ : Γ.integral (fun z => poleProduct (a :: l) z * f z) =
        Γ.integral (fun z => poleProduct l z * g z + f a * poleProduct (a :: l) z) := by
      apply Γ.integral_congr
      intro z hz
      exact pole_decomposition f a l z (ne_of_mem_of_not_mem hz haΓ)
    have hdC : (∮ z in C(c, R), poleProduct (a :: l) z * f z) =
        ∮ z in C(c, R), poleProduct l z * g z + f a * poleProduct (a :: l) z := by
      apply circleIntegral.integral_congr hR
      intro z hz
      exact pole_decomposition f a l z
        (ne_of_mem_of_not_mem hz (Set.disjoint_left.mp sphere_disjoint_ball · haC))
    rw [hdΓ, hdC, Γ.integral_add _ _ hpgΓ hconstΓ,
      circleIntegral.integral_add hpgC hconstC, Γ.integral_const_mul,
      circleIntegral.integral_const_mul, ih hlt havt hwit g hg,
      Γ.integral_poleProduct (a :: l) havoid hwind, _root_.Contour.integral_poleProduct (a :: l) c R hR hl]

end Contour
