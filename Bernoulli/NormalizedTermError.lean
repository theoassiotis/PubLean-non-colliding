module
public import Bernoulli.MinimalDeterminantSum

/-! A uniform bound for each normalized determinant summand. Small powers
are supplied by degree cancellation, independently of the endpoint values. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous
namespace CollisionTail

theorem power_gap_bound (a ε : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hε : a ≤ ε)
    (d m : ℕ) (hdm : d < m) : a ^ m ≤ ε * a ^ d := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hdm)
  rw [pow_add, pow_succ]
  have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ ha ha₁ : a ^ l ≤ 1)
    (mul_nonneg (pow_nonneg ha d) ha)
  have hh' := mul_le_mul_of_nonneg_left hε (pow_nonneg ha d)
  nlinarith

theorem normalizedTerm_error {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (U : Fin N → ℂ) (b : ℕ → Fin N → ℂ) (c : ℕ → ℂ) (n k : Fin N → ℕ)
    (M : ℕ) (hk : ∀ i, k i ≤ M) (R B a ε : ℝ)
    (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (haε : a ≤ ε)
    (hU : ∀ i, ‖U i‖ ≤ R) (hb : ∀ i j, ‖b (n i) j‖ ≤ B)
    (hc : ∀ i, ‖c (n i)‖ ≤ B) (he : ∀ i j, ‖b (n i) j - c (n i)‖ ≤ B * ε) :
    ‖normalizedTerm rate x U b (a : ℂ) n k -
        minimalTerm rate x U c n k * (a : ℂ) ^ collisionDegree N‖ ≤
      ‖derivativeDet rate x n k‖ * ((N.factorial : ℝ) * (N + 1) * (B * R ^ M) ^ (N + 1)) *
        ε * a ^ collisionDegree N := by
  classical
  let W := B * R ^ M
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hR)
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hε : 0 ≤ ε := ha.trans haε
  have hUp (i j : Fin N) : ‖U j ^ k i‖ ≤ R ^ M := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hU j) _).trans (pow_le_pow_right₀ hR (hk i))
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => U j ^ k i * b (n i) j
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => U j ^ k i * c (n i)
  have hA (i j : Fin N) : ‖A i j‖ ≤ W := by
    change ‖U j ^ k i * b (n i) j‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hUp i j) (hb i j) (norm_nonneg _) (pow_nonneg hR₀ M)).trans_eq (by dsimp [W]; ring)
  have hD (i j : Fin N) : ‖D i j‖ ≤ W := by
    change ‖U j ^ k i * c (n i)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hUp i j) (hc i) (norm_nonneg _) (pow_nonneg hR₀ M)).trans_eq (by dsimp [W]; ring)
  have hAD (i j : Fin N) : ‖A i j - D i j‖ ≤ ε * W := by
    change ‖U j ^ k i * b (n i) j - U j ^ k i * c (n i)‖ ≤ _
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul (hUp i j) (he i j) (norm_nonneg _) (pow_nonneg hR₀ M)).trans_eq (by dsimp [W]; ring)
  by_cases hinj : Function.Injective (fun i => n i + k i)
  · have hdeg := injective_sum_lower (fun i => n i + k i) hinj
    by_cases hmin : (∑ i, (n i + k i)) = collisionDegree N
    · have hd := norm_determinant_error A D W (ε * W) hW (mul_nonneg hε hW₀) hA hD hAD
      have hid : normalizedTerm rate x U b (a : ℂ) n k -
          minimalTerm rate x U c n k * (a : ℂ) ^ collisionDegree N =
        derivativeDet rate x n k * (A.det - D.det) * (a : ℂ) ^ collisionDegree N := by
        simp only [normalizedTerm, minimalTerm, hmin]
        change derivativeDet rate x n k * A.det * _ -
          (derivativeDet rate x n k * D.det) * _ = _
        ring
      rw [hid, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (norm_nonneg (derivativeDet rate x n k)))
        (pow_nonneg ha (collisionDegree N))
      apply hh.trans
      have hf : 0 ≤ (N.factorial : ℝ) := Nat.cast_nonneg _
      have hh' : (N : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.le_succ N
      have hmul := mul_le_mul_of_nonneg_left hh'
        (show 0 ≤ ‖derivativeDet rate x n k‖ * (N.factorial : ℝ) * W ^ (N + 1) * ε * a ^ collisionDegree N by positivity)
      dsimp only [W] at *
      simp only [pow_succ, Nat.cast_add, Nat.cast_one] at hmul ⊢
      nlinarith only [hmul]
    · have hg : collisionDegree N < ∑ i, (n i + k i) := lt_of_le_of_ne hdeg (Ne.symm hmin)
      have hp := power_gap_bound a ε ha ha₁ haε (collisionDegree N) _ hg
      have hd := norm_determinant_le A W hW₀ hA
      simp only [normalizedTerm, minimalTerm, ite_eq_right hmin, zero_mul, sub_zero,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
      change ‖derivativeDet rate x n k‖ * ‖A.det‖ * a ^ (∑ i, (n i + k i)) ≤ _
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left hd (norm_nonneg (derivativeDet rate x n k))) hp
        (pow_nonneg ha _) (show 0 ≤ ‖derivativeDet rate x n k‖ * ((N.factorial : ℝ) * W ^ N) by positivity)
      apply hh.trans
      have hw := mul_le_mul_of_nonneg_left hW
        (show 0 ≤ ‖derivativeDet rate x n k‖ * (N.factorial : ℝ) * W ^ N * ε * a ^ collisionDegree N by positivity)
      have hn : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.succ_pos N
      have hn' := mul_le_mul_of_nonneg_right hn
        (show 0 ≤ ‖derivativeDet rate x n k‖ * (N.factorial : ℝ) * W ^ (N + 1) * ε * a ^ collisionDegree N by positivity)
      dsimp only [W] at *
      simp only [pow_succ, Nat.cast_add, Nat.cast_one] at hn' ⊢
      nlinarith only [hw, hn']
  · have hz := derivativeDet_zero_of_repeated rate x n k hinj
    simp only [normalizedTerm, minimalTerm, hz, zero_mul, norm_zero, ite_self, sub_self, le_refl]

end CollisionTail
