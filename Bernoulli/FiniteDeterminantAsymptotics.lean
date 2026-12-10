module
public import Bernoulli.NormalizedTermError

/-! The uniform polynomial remainder after summing every pair-index family.
This is the finite algebraic estimate underlying (253). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous
namespace CollisionTail

theorem finite_normalized_expansion_error {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (M : ℕ) (hN : N ≤ M + 1) (c : ℕ → ℂ) (hc₀ : c 0 = 1)
    (B : ℝ) (hB : 1 ≤ B) (hc : ∀ n ≤ M, ‖c n‖ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Fin N → ℂ) (b : ℕ → Fin N → ℂ) (R a ε : ℝ),
      1 ≤ R → 0 ≤ a → a ≤ 1 → a ≤ ε →
      (∀ i, ‖U i‖ ≤ R) → (∀ n ≤ M, ∀ j, ‖b n j‖ ≤ B) →
      (∀ n ≤ M, ∀ j, ‖b n j - c n‖ ≤ B * ε) →
      ‖(N.factorial : ℂ)⁻¹ *
          (∑ n : Fin N → Fin (M + 1), ∑ k : Fin N → Fin (M + 1),
            normalizedTerm rate x U b (a : ℂ) (fun i => (n i).val) (fun i => (k i).val)) -
        (h rate x : ℂ) * (Matrix.vandermonde U).det * (a : ℂ) ^ collisionDegree N‖ ≤
        C * ε * a ^ collisionDegree N * R ^ (M * (N + 1)) := by
  classical
  let S := ∑ n : Fin N → Fin (M + 1), ∑ k : Fin N → Fin (M + 1),
    ‖derivativeDet rate x (fun i => (n i).val) (fun i => (k i).val)‖
  let D := ‖(N.factorial : ℂ)⁻¹‖ * S * ((N.factorial : ℝ) * (N + 1) * B ^ (N + 1))
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D + 1, by positivity, ?_⟩
  intro U b R a ε hR ha ha₁ haε hU hb he
  have hε : 0 ≤ ε := ha.trans haε
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  let T (n k : Fin N → Fin (M + 1)) :=
    normalizedTerm rate x U b (a : ℂ) (fun i => (n i).val) (fun i => (k i).val) -
      minimalTerm rate x U c (fun i => (n i).val) (fun i => (k i).val) *
        (a : ℂ) ^ collisionDegree N
  have hid : (N.factorial : ℂ)⁻¹ *
      (∑ n : Fin N → Fin (M + 1), ∑ k : Fin N → Fin (M + 1),
        normalizedTerm rate x U b (a : ℂ) (fun i => (n i).val) (fun i => (k i).val)) -
        (h rate x : ℂ) * (Matrix.vandermonde U).det * (a : ℂ) ^ collisionDegree N =
      (N.factorial : ℂ)⁻¹ * ∑ n, ∑ k, T n k := by
    simp only [T, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, ← mul_assoc]
    rw [minimal_sum rate x U c hc₀ M hN]
  rw [hid, norm_mul]
  have hnorm (n k : Fin N → Fin (M + 1)) :
      ‖T n k‖ ≤ ‖derivativeDet rate x (fun i => (n i).val) (fun i => (k i).val)‖ *
        ((N.factorial : ℝ) * (N + 1) * B ^ (N + 1)) *
          ε * a ^ collisionDegree N * R ^ (M * (N + 1)) := by
    have hh := normalizedTerm_error rate x U b c (fun i => (n i).val) (fun i => (k i).val)
      M (fun i => Nat.le_of_lt_succ (k i).isLt) R B a ε hR hB ha ha₁ haε hU
      (fun i j => hb (n i).val (Nat.le_of_lt_succ (n i).isLt) j)
      (fun i => hc (n i).val (Nat.le_of_lt_succ (n i).isLt))
      (fun i j => he (n i).val (Nat.le_of_lt_succ (n i).isLt) j)
    apply hh.trans_eq
    rw [mul_pow, ← pow_mul]
    ring
  have hsum : ‖∑ n, ∑ k, T n k‖ ≤
      S * ((N.factorial : ℝ) * (N + 1) * B ^ (N + 1)) * ε * a ^ collisionDegree N *
        R ^ (M * (N + 1)) := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun n (_ : n ∈ Finset.univ) => (norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hnorm n k)))).trans_eq
    simp only [S, Finset.sum_mul]
  have hh := mul_le_mul_of_nonneg_left hsum (norm_nonneg (N.factorial : ℂ)⁻¹)
  apply hh.trans
  dsimp only [D]
  have hp : 0 ≤ ε * a ^ collisionDegree N * R ^ (M * (N + 1)) := by positivity
  nlinarith only [hp]

end CollisionTail
