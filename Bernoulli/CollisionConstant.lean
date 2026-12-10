module
public import Bernoulli.Proposition310Paper
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The explicit Gamma-product constant A_N in Theorem 1.13. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Real
namespace CollisionTail

noncomputable def collisionConstant (N : ℕ) : ℝ :=
  (N.factorial : ℝ)⁻¹ * ∏ i : Fin N,
    Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2) / Real.Gamma (3 / 2)

theorem collisionConstant_pos (N : ℕ) : 0 < collisionConstant N := by
  apply mul_pos (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos N))
  apply Finset.prod_pos
  intro i _
  apply div_pos (Real.Gamma_pos_of_pos _) (Real.Gamma_pos_of_pos (by norm_num))
  positivity

theorem collisionConstant_zero : collisionConstant 0 = 1 := by simp [collisionConstant]

theorem collisionConstant_one : collisionConstant 1 = 1 := by
  have hG : Real.Gamma (3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  norm_num [collisionConstant, hG]

theorem collisionConstant_succ_raw (N : ℕ) :
    collisionConstant (N + 1) = collisionConstant N *
      (Real.Gamma (1 + ((N + 1 : ℕ) : ℝ) / 2) / ((N + 1 : ℕ) * Real.Gamma (3 / 2))) := by
  simp only [collisionConstant, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    Nat.factorial_succ, Nat.cast_mul, mul_inv]
  ring

theorem gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  have h := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  norm_num only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

theorem collisionConstant_succ (N : ℕ) :
    collisionConstant (N + 1) = collisionConstant N *
      (Real.Gamma (((N + 1 : ℕ) : ℝ) / 2) / Real.sqrt Real.pi) := by
  rw [collisionConstant_succ_raw, gamma_three_halves]
  have harg : 1 + ((N + 1 : ℕ) : ℝ) / 2 = ((N + 1 : ℕ) : ℝ) / 2 + 1 := by ring
  rw [harg, Real.Gamma_add_one (by positivity : ((N + 1 : ℕ) : ℝ) / 2 ≠ 0)]
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- The two-step recurrence expected of the normalized GOE integral. -/
theorem collisionConstant_add_two (N : ℕ) :
    collisionConstant (N + 2) = collisionConstant N *
      ((N.factorial : ℝ) / (2 ^ N * Real.sqrt Real.pi)) := by
  rw [show N + 2 = (N + 1) + 1 by omega, collisionConstant_succ, collisionConstant_succ]
  have harg : (((N + 1 + 1 : ℕ) : ℝ) / 2) = ((N + 1 : ℕ) : ℝ) / 2 + 1 / 2 := by
    push_cast
    ring
  rw [harg]
  have hg := Real.Gamma_mul_Gamma_add_half (((N + 1 : ℕ) : ℝ) / 2)
  have hdouble : 2 * (((N + 1 : ℕ) : ℝ) / 2) = (N : ℝ) + 1 := by push_cast; ring
  have hexponent : 1 - 2 * (((N + 1 : ℕ) : ℝ) / 2) = -(N : ℝ) := by push_cast; ring
  rw [hexponent, hdouble, Real.Gamma_nat_eq_factorial, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast] at hg
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ht : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  calc
    _ = collisionConstant N * ((Real.Gamma (((N + 1 : ℕ) : ℝ) / 2) *
        Real.Gamma (((N + 1 : ℕ) : ℝ) / 2 + 1 / 2)) /
        (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by ring
    _ = _ := by rw [hg]; field_simp

theorem collisionConstant_two : collisionConstant 2 = 1 / Real.sqrt Real.pi := by
  simpa only [Nat.zero_add, collisionConstant_zero, Nat.factorial_zero, Nat.cast_one,
    pow_zero, one_mul] using collisionConstant_add_two 0

theorem collisionConstant_three : collisionConstant 3 = 1 / (2 * Real.sqrt Real.pi) := by
  simpa only [Nat.reduceAdd, collisionConstant_one, Nat.factorial_one, Nat.cast_one,
    pow_one, one_mul] using collisionConstant_add_two 1

/-- The base cases and the two-step recurrence uniquely determine A_N.
This reduces the Gaussian integral evaluation to the same recurrence. -/
theorem collisionConstant_unique (f : ℕ → ℝ) (hzero : f 0 = 1) (hone : f 1 = 1)
    (hrec : ∀ N, f (N + 2) = f N * ((N.factorial : ℝ) / (2 ^ N * Real.sqrt Real.pi))) :
    ∀ N, f N = collisionConstant N := by
  apply Nat.twoStepInduction
  · rw [hzero, collisionConstant_zero]
  · rw [hone, collisionConstant_one]
  · intro N hN _
    rw [hrec, hN, collisionConstant_add_two]

end CollisionTail
