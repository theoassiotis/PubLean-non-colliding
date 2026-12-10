module
public import Bernoulli.LeadingIndexFamilies

/-! Exact evaluation of each leading family in Step 4 of Proposition 3.10.
Both permutation signs cancel, leaving h_N times the Vandermonde. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous
namespace CollisionTail

theorem determinant_row_column_factors {N : ℕ} (v : Fin N → ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.of fun i j => v i * A i j).det = (Matrix.of fun i j => v j * A i j).det := by
  rw [Matrix.det_mul_column, Matrix.det_mul_row]

theorem leading_derivative_determinant {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (σ : Equiv.Perm (Fin N)) :
    (Matrix.of fun i j => (-1 : ℂ) ^ (σ i).val *
      (iteratedDeriv (σ j).val (rho rate (x i)) 0 / ((σ j).val.factorial : ℂ))).det =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (h rate x : ℂ) := by
  classical
  rw [determinant_row_column_factors (fun i => (-1 : ℂ) ^ (σ i).val)]
  rw [h_eq_derivative_determinant]
  have hp := Matrix.det_permute' σ (Matrix.of fun i j : Fin N =>
    (-1 : ℂ) ^ j.val * iteratedDeriv j.val (rho rate (x i)) 0 / (j.val.factorial : ℂ))
  convert! hp using 1
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
  ring

theorem leading_power_determinant {N : ℕ} (U : Fin N → ℂ) (σ : Equiv.Perm (Fin N)) :
    (Matrix.of fun i j => U j ^ (σ i).val).det =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Matrix.vandermonde U).det := by
  have hp := Matrix.det_permute σ (Matrix.vandermonde U).transpose
  rw [Matrix.det_transpose] at hp
  convert! hp using 1

theorem leading_expansionTerm {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (U : Fin N → ℂ) (c : ℕ → ℂ) (hc : c 0 = 1) (s : ℂ) (σ : Equiv.Perm (Fin N)) :
    expansionTerm rate x U (fun n _ => c n) s (fun _ => 0) (fun i => (σ i).val) =
      (h rate x : ℂ) * (Matrix.vandermonde U).det * s⁻¹ ^ collisionDegree N := by
  classical
  have hsum : (∑ i, (σ i).val) = collisionDegree N :=
    Equiv.sum_comp (σ : Fin N ≃ Fin N) (fun i => i.val)
  simp only [expansionTerm, zero_add, Nat.factorial_zero, Nat.cast_one, div_one, hc, mul_one]
  rw [leading_derivative_determinant, leading_power_determinant, hsum]
  have hsign : (((Equiv.Perm.sign σ : ℤ) : ℂ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    _ = (((Equiv.Perm.sign σ : ℤ) : ℂ)) ^ 2 *
      ((h rate x : ℂ) * (Matrix.vandermonde U).det * s⁻¹ ^ collisionDegree N) := by ring
    _ = _ := by rw [hsign, one_mul]

end CollisionTail
