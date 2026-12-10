module

public import Bernoulli.ContourKernel
public import Bernoulli.MixedEigenfunction

/-! Finite row identities for the path-defined update kernels. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Inhomogeneous

namespace Geometric

/-- The finite geometric row has an explicit boundary remainder. -/
theorem finite_rho_row (E : Environment) (r x B : ℕ) (hx : x ≤ B) (w : ℂ)
    (hw : 1 + (E.beta r : ℂ) * w ≠ 0) :
    (∑ z ∈ Finset.range B, (step E r x z : ℂ) * rho E.rate z w) =
      rho E.rate x w * (1 + (E.beta r : ℂ) * w)⁻¹ -
      (tail E r x (B - x) : ℂ) * rho E.rate B w * (1 + (E.beta r : ℂ) * w)⁻¹ := by
  have hB : B = x + (B - x) := by omega
  have hzero : (∑ z ∈ Finset.range x, (step E r x z : ℂ) * rho E.rate z w) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    simp [step_eq_zero_of_lt E r x z (Finset.mem_range.mp hz)]
  have hsum : (∑ z ∈ Finset.range B, (step E r x z : ℂ) * rho E.rate z w) =
      ∑ k ∈ Finset.range (B - x), eigenTerm E r x k w := by
    conv_lhs => rw [hB, Finset.sum_range_add]
    simp only [hzero, zero_add, step_add, eigenTerm]
  rw [hsum, eigenTerm_partial_sum E r x (B - x) w hw]
  have ht := tail_mul_rho E r x (B - x) w
  rw [← hB] at ht
  simp only [div_eq_mul_inv]
  linear_combination ht * (1 + (E.beta r : ℂ) * w)⁻¹

end Geometric

namespace Mixed

/-- Both update rules have a finite row identity modulo the terminal characteristic
polynomial. The cutoff has one extra site to include the Bernoulli jump at the boundary. -/
theorem finite_rho_row (E : Environment) (r x y : ℕ) (hxy : x ≤ y) :
    ∃ a : ℝ, ∀ w : ℂ, 1 + (E.beta r : ℂ) * w ≠ 0 →
      (∑ z : Fin (y + 2), (step E r x z.val : ℂ) * rho E.rate z.val w) =
        rho E.rate x w * multiplier E r w -
          (a : ℂ) * rho E.rate (y + 2) w * multiplier E r w := by
  classical
  cases h : E.geometric r with
  | true =>
    refine ⟨Geometric.tail E.toGeometric r x (y + 2 - x), fun w hw => ?_⟩
    simp only [step, multiplier, h, ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun z : ℕ =>
      (Geometric.step E.toGeometric r x z : ℂ) * rho E.rate z w) (y + 2)]
    simpa only [Environment.toGeometric] using
      Geometric.finite_rho_row E.toGeometric r x (y + 2) (by omega) w hw
  | false =>
    refine ⟨0, fun w _ => ?_⟩
    simp only [step, multiplier, h, Bool.false_eq_true, ite_false, ofReal_zero, zero_mul,
      sub_zero, bernoulli_rho_atoms, Finset.sum_add_distrib]
    have hx : x < y + 2 := by omega
    have hx' : x + 1 < y + 2 := by omega
    have h₀ (z : Fin (y + 2)) : z.val = x ↔ z = ⟨x, hx⟩ := by
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have h₁ (z : Fin (y + 2)) : z.val = x + 1 ↔ z = ⟨x + 1, hx'⟩ := by
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [h₀, h₁, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simpa only [Bernoulli.rho, mul_comm (1 - (E.alpha r : ℂ) * w)] using
      Bernoulli.one_step_eigenfunction E.toEnvironment r x w

end Mixed
