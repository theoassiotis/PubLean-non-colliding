module
public import Bernoulli.NormalizedDeterminantExpansion

/-! Summing the entire lowest-degree family, including its exact factorial
normalization. No limiting or summability premise is used. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous
namespace CollisionTail

theorem minimalTerm_zero_unless_leading {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (U : Fin N → ℂ) (c : ℕ → ℂ) (n k : Fin N → ℕ)
    (h : ¬((∀ i, n i = 0) ∧ ∃ σ : Equiv.Perm (Fin N), ∀ i, k i = (σ i).val)) :
    minimalTerm rate x U c n k = 0 := by
  classical
  unfold minimalTerm
  split_ifs with he
  · by_cases hk : Function.Injective k
    · exact False.elim (h (minimum_degree_classification n k hk he))
    · rw [constant_power_det_zero U c n k hk, mul_zero]
  · rfl

theorem minimal_sum {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (U : Fin N → ℂ) (c : ℕ → ℂ) (hc : c 0 = 1) (M : ℕ) (hN : N ≤ M + 1) :
    (N.factorial : ℂ)⁻¹ *
      (∑ n : Fin N → Fin (M + 1), ∑ k : Fin N → Fin (M + 1),
        minimalTerm rate x U c (fun i => (n i).val) (fun i => (k i).val)) =
      (h rate x : ℂ) * (Matrix.vandermonde U).det := by
  classical
  have houter : (∑ n : Fin N → Fin (M + 1), ∑ k : Fin N → Fin (M + 1),
        minimalTerm rate x U c (fun i => (n i).val) (fun i => (k i).val)) =
      ∑ k : Fin N → Fin (M + 1), minimalTerm rate x U c (fun _ => 0) (fun i => (k i).val) := by
    apply Finset.sum_eq_single (fun _ => (0 : Fin (M + 1)))
    · intro n _ hn
      apply Finset.sum_eq_zero
      intro k _
      apply minimalTerm_zero_unless_leading
      intro h
      apply hn
      funext i
      exact Fin.ext (h.1 i)
    · simp
  rw [houter]
  let lead (σ : Equiv.Perm (Fin N)) : Fin N → Fin (M + 1) :=
    fun i => ⟨(σ i).val, (σ i).isLt.trans_le hN⟩
  have hlead : Function.Injective lead := by
    intro σ τ hστ
    apply Equiv.ext
    intro i
    have he := congrArg (fun z : Fin (M + 1) => z.val) (congrFun hστ i)
    exact Fin.ext he
  have hsum : (∑ σ : Equiv.Perm (Fin N),
        minimalTerm rate x U c (fun _ => 0) (fun i => (lead σ i).val)) =
      ∑ k : Fin N → Fin (M + 1),
        minimalTerm rate x U c (fun _ => 0) (fun i => (k i).val) := by
    apply Fintype.sum_of_injective lead hlead
    · intro k hk
      apply minimalTerm_zero_unless_leading
      intro h
      obtain ⟨σ, hσ⟩ := h.2
      apply hk
      refine ⟨σ, ?_⟩
      funext i
      exact Fin.ext (hσ i).symm
    · intro σ
      rfl
  rw [← hsum]
  have heval (σ : Equiv.Perm (Fin N)) :
      minimalTerm rate x U c (fun _ => 0) (fun i => (lead σ i).val) =
        (h rate x : ℂ) * (Matrix.vandermonde U).det := minimalTerm_leading rate x U c hc σ
  simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero N), one_mul]

end CollisionTail
