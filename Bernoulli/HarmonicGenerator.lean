module

public import Bernoulli.OneStepHarmonicity
public import Bernoulli.MinorSemigroup

/-! The pure-birth generator annihilates h_N. The proof differentiates the
coefficient determinant shear, without assuming invertibility of the matrix. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous

namespace CollisionTail

noncomputable def harmonicLowerRow (rate : ℕ → ℝ) (x : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else harmonicPolynomial rate (j - 1) x

theorem harmonic_shear_det (rate : ℕ → ℝ) {N : ℕ} (x : Fin N → ℕ) (a : ℝ) :
    (Matrix.of fun i j : Fin N => harmonicPolynomial rate j.val (x i) +
      a * harmonicLowerRow rate (x i) j.val).det = h rate x := by
  cases N with
  | zero => simp [h]
  | succ n =>
    symm
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => -a)
    · intro i
      simp [harmonicLowerRow, harmonicPolynomial]
    · intro i j
      change harmonicPolynomial rate (j.val + 1) (x i) =
        harmonicPolynomial rate (j.val + 1) (x i) + a * harmonicLowerRow rate (x i) (j.val + 1) +
          -a * harmonicPolynomial rate j.val (x i)
      simp only [harmonicLowerRow, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel]
      ring

theorem harmonic_row_shift_sum_zero (rate : ℕ → ℝ) {N : ℕ} (x : Fin N → ℕ) :
    (∑ i : Fin N, ((Matrix.of fun k j : Fin N => harmonicPolynomial rate j.val (x k)).updateRow i
      (fun j => harmonicLowerRow rate (x i) j.val)).det) = 0 := by
  let A : ℝ → Matrix (Fin N) (Fin N) ℝ := fun a i j =>
    harmonicPolynomial rate j.val (x i) + a * harmonicLowerRow rate (x i) j.val
  let D : Matrix (Fin N) (Fin N) ℝ := fun i j => harmonicLowerRow rate (x i) j.val
  have hd : HasDerivAt A D 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [A, D, Pi.add_apply, id_eq, one_mul, zero_add] using! (hasDerivAt_const (0 : ℝ)
      (harmonicPolynomial rate j.val (x i))).add ((hasDerivAt_id (0 : ℝ)).mul_const
        (harmonicLowerRow rate (x i) j.val))
  have hdet := MinorSemigroup.det_hasDerivAt A D 0 hd
  have he : (fun a => (A a).det) = fun _ => h rate x := by
    funext a
    exact harmonic_shear_det rate x a
  rw [he] at hdet
  have hz := hdet.unique (hasDerivAt_const (0 : ℝ) (h rate x))
  simpa only [A, D, zero_mul, add_zero, Matrix.updateRow, Matrix.of] using! hz

theorem harmonicPolynomial_birth (rate : ℕ → ℝ) (j x : ℕ) :
    harmonicPolynomial rate j (x + 1) = harmonicPolynomial rate j x +
      (rate x)⁻¹ * harmonicLowerRow rate x j := by
  cases j with
  | zero => simp [harmonicPolynomial, harmonicLowerRow]
  | succ j =>
    simpa only [harmonicPolynomial, harmonicLowerRow, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, ite_false, Nat.add_sub_cancel] using positivePolynomial_coeff_succ rate x j

theorem h_birth_difference (rate : ℕ → ℝ) (hr : ∀ k, 0 < rate k) {N : ℕ}
    (x : Fin N → ℕ) (i : Fin N) :
    rate (x i) * (h rate (PureBirth.jump x i) - h rate x) =
      ((Matrix.of fun k j : Fin N => harmonicPolynomial rate j.val (x k)).updateRow i
        (fun j => harmonicLowerRow rate (x i) j.val)).det := by
  let A : Matrix (Fin N) (Fin N) ℝ := fun k j => harmonicPolynomial rate j.val (x k)
  let v : Fin N → ℝ := fun j => harmonicLowerRow rate (x i) j.val
  have he : (Matrix.of fun k j : Fin N => harmonicPolynomial rate j.val (PureBirth.jump x i k)) =
      A.updateRow i (A i + (rate (x i))⁻¹ • v) := by
    ext k j
    by_cases hk : k = i
    · subst k
      simp only [Matrix.of_apply, PureBirth.jump, Function.update_self, Matrix.updateRow_self,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, v]
      exact harmonicPolynomial_birth rate j.val (x i)
    · simp [A, Matrix.updateRow, PureBirth.jump, Function.update_apply, hk]
  change rate (x i) * ((Matrix.of fun k j : Fin N =>
    harmonicPolynomial rate j.val (PureBirth.jump x i k)).det - A.det) = _
  rw [he, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  change rate (x i) * (A.det + (rate (x i))⁻¹ * (A.updateRow i v).det - A.det) = (A.updateRow i v).det
  field_simp [(hr (x i)).ne']
  ring

/-- The actual independent pure-birth generator kills h_N. -/
theorem h_birth_generator_zero (rate : ℕ → ℝ) (hr : ∀ k, 0 < rate k) {N : ℕ}
    (x : Fin N → ℕ) :
    (∑ i : Fin N, rate (x i) * (h rate (PureBirth.jump x i) - h rate x)) = 0 := by
  simp_rw [h_birth_difference rate hr]
  exact harmonic_row_shift_sum_zero rate x

end CollisionTail
