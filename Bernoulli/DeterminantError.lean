module
public import Bernoulli.GaussianJointCharacteristic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Explicit finite product and determinant perturbation estimates. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CollisionTail

theorem norm_product_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) (B : ℝ)
    (_hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∏ i ∈ s, f i‖ ≤ B ^ s.card := by
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hf).trans_eq (by simp)

theorem norm_product_error {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (B δ : ℝ)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) (hg : ∀ i ∈ s, ‖g i‖ ≤ B)
    (he : ∀ i ∈ s, ‖f i - g i‖ ≤ δ) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * B ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hB₀ : 0 ≤ B := zero_le_one.trans hB
    have hh := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => he i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hid : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
      f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [hid]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have h₁ := mul_le_mul (hf a (Finset.mem_insert_self _ _)) hh (norm_nonneg _) hB₀
    have h₂ := mul_le_mul (he a (Finset.mem_insert_self _ _))
      (norm_product_le s g B hB₀ (fun i hi => hg i (Finset.mem_insert_of_mem hi)))
      (norm_nonneg _) hδ
    have h₃ := mul_le_mul_of_nonneg_right hB (mul_nonneg (pow_nonneg hB₀ s.card) hδ)
    push_cast
    rw [pow_succ]
    nlinarith

theorem norm_determinant_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hA : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (N.factorial : ℝ) * B ^ N := by
  classical
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  have hh := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) =>
    (norm_mul_le ((Equiv.Perm.sign σ : ℤ) : ℂ) (∏ i, A (σ i) i)).trans
      (mul_le_mul (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h] : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ ≤ 1)
        (norm_product_le Finset.univ (fun i => A (σ i) i) B hB (fun i _ => hA (σ i) i))
        (norm_nonneg _) zero_le_one))
  simpa only [one_mul, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
    Fintype.card_perm, nsmul_eq_mul] using hh

theorem norm_determinant_error {N : ℕ} (A D : Matrix (Fin N) (Fin N) ℂ) (B δ : ℝ)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hA : ∀ i j, ‖A i j‖ ≤ B)
    (hD : ∀ i j, ‖D i j‖ ≤ B) (he : ∀ i j, ‖A i j - D i j‖ ≤ δ) :
    ‖A.det - D.det‖ ≤ (N.factorial : ℝ) * N * B ^ N * δ := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hh : (∑ σ : Equiv.Perm (Fin N),
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, A (σ i) i) -
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, D (σ i) i)‖) ≤
      ∑ _σ : Equiv.Perm (Fin N), (N : ℝ) * B ^ N * δ := by
    apply Finset.sum_le_sum
    intro σ _
    rw [← mul_sub, norm_mul]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      norm_product_error Finset.univ (fun i => A (σ i) i) (fun i => D (σ i) i)
        B δ hB hδ (fun i _ => hA (σ i) i) (fun i _ => hD (σ i) i) (fun i _ => he (σ i) i)
  apply hh.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end CollisionTail
