module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The characteristic polynomials shared by Bernoulli and geometric updates. -/
@[expose] public section
set_option autoImplicit false

namespace Inhomogeneous

/-- Equation (9) of arXiv:2606.27261v1, with the spatial rates as an explicit argument. -/
noncomputable def rho (rate : ℕ → ℝ) (x : ℕ) (w : ℂ) : ℂ :=
  ∏ k ∈ Finset.range x, (1 - w / (rate k : ℂ))

@[simp] theorem rho_zero (rate : ℕ → ℝ) (w : ℂ) : rho rate 0 w = 1 := by
  simp [rho]

theorem rho_succ (rate : ℕ → ℝ) (x : ℕ) (w : ℂ) :
    rho rate (x + 1) w = rho rate x w * (1 - w / (rate x : ℂ)) :=
  Finset.prod_range_succ _ _

end Inhomogeneous
