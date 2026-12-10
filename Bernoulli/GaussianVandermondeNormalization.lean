module
public import Bernoulli.GaussianChamberEvaluation

/-! Arbitrary-dimensional Gaussian--Vandermonde normalization.
The Gamma-product coefficient follows from the evaluated ordered integral;
no GOE normalization is assumed. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory CollisionTail
namespace GaussianVandermonde

theorem gaussianChamberIntegral_even_step (m : ℕ) :
    gaussianChamberIntegral (2 * (m + 1)) = gaussianChamberIntegral (2 * m) *
      (2 * (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + 1 / 2)) := by
  simp only [gaussianChamberIntegral_even_value, Fin.prod_univ_castSucc,
    Fin.val_castSucc, Fin.val_last, pow_succ]
  ring

theorem gaussianChamberIntegral_odd_step (m : ℕ) :
    gaussianChamberIntegral (2 * (m + 1) + 1) = gaussianChamberIntegral (2 * m + 1) *
      (2 * (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + 1 + 1 / 2)) := by
  simp only [gaussianChamberIntegral_odd_value, Fin.prod_univ_castSucc,
    Fin.val_castSucc, Fin.val_last, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem gamma_half_factor_even (m : ℕ) :
    (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + 1 / 2) =
      ((2 * m).factorial : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ (2 * m) := by
  have hh := Real.Gamma_mul_Gamma_add_half ((m : ℝ) + 1 / 2)
  have he : 1 - 2 * ((m : ℝ) + 1 / 2) = -((2 * m : ℕ) : ℝ) := by push_cast; ring
  have hd : 2 * ((m : ℝ) + 1 / 2) = ((2 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [he, hd, show (m : ℝ) + 1 / 2 + 1 / 2 = (m : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at hh
  calc
    _ = Real.Gamma ((m : ℝ) + 1 / 2) * (m.factorial : ℝ) := mul_comm _ _
    _ = _ := hh
    _ = _ := by ring

theorem gamma_half_factor_odd (m : ℕ) :
    (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + 1 + 1 / 2) =
      ((2 * m + 1).factorial : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ (2 * m + 1) := by
  have hh := Real.Gamma_mul_Gamma_add_half ((m : ℝ) + 1)
  have he : 1 - 2 * ((m : ℝ) + 1) = -((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hd : 2 * ((m : ℝ) + 1) = ((2 * m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [he, hd, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at hh
  calc
    _ = _ := hh
    _ = _ := by ring

theorem sqrt_pi_factor (a b : ℝ) (hb : b ≠ 0) :
    2 * (a * Real.sqrt Real.pi / b) =
      (2 * Real.pi) * (a / (b * Real.sqrt Real.pi)) := by
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  linear_combination a * Real.sq_sqrt Real.pi_pos.le

theorem gaussianChamberIntegral_add_two (N : ℕ) :
    gaussianChamberIntegral (N + 2) = gaussianChamberIntegral N *
      ((2 * Real.pi) * ((N.factorial : ℝ) / ((2 : ℝ) ^ N * Real.sqrt Real.pi))) := by
  rcases Nat.even_or_odd N with hN | hN
  · obtain ⟨m, hm⟩ := hN
    have he : N = 2 * m := by omega
    rw [he]
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, gaussianChamberIntegral_even_step]
    congr 1
    rw [mul_assoc, gamma_half_factor_even, sqrt_pi_factor _ _ (by positivity)]
  · obtain ⟨m, hm⟩ := hN
    subst N
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, gaussianChamberIntegral_odd_step]
    congr 1
    rw [mul_assoc, gamma_half_factor_odd, sqrt_pi_factor _ _ (by positivity)]

theorem gaussian_prefactor_add_two (N : ℕ) :
    (2 * Real.pi) ^ (-((N + 2 : ℕ) : ℝ) / 2) =
      (2 * Real.pi) ^ (-(N : ℝ) / 2) / (2 * Real.pi) := by
  have he : -((N + 2 : ℕ) : ℝ) / 2 = -(N : ℝ) / 2 + (-1) := by push_cast; ring
  rw [he, Real.rpow_add (by positivity : 0 < 2 * Real.pi), Real.rpow_neg_one]
  ring

theorem gaussianCollisionConstant_add_two (N : ℕ) :
    gaussianCollisionConstant (N + 2) = gaussianCollisionConstant N *
      ((N.factorial : ℝ) / ((2 : ℝ) ^ N * Real.sqrt Real.pi)) := by
  rw [gaussianCollisionConstant_eq_chamberIntegral, gaussianCollisionConstant_eq_chamberIntegral,
    gaussian_prefactor_add_two, gaussianChamberIntegral_add_two]
  have hp : 2 * Real.pi ≠ 0 := by positivity
  field_simp

end GaussianVandermonde

namespace CollisionTail

/-- The explicit GOE normalization used in Section 4.1 of the pinned paper. -/
theorem gaussianCollisionConstant_eq_collisionConstant (N : ℕ) :
    gaussianCollisionConstant N = collisionConstant N :=
  (gaussianCollisionConstant_eq_iff_add_two.mpr GaussianVandermonde.gaussianCollisionConstant_add_two) N

end CollisionTail
