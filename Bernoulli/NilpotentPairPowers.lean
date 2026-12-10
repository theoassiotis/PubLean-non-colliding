module
public import Bernoulli.GrassmannVolume

/-! Divided powers of commuting square-zero pairs. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace GaussianVandermonde

theorem square_zero_add_pow {A : Type*} [Ring A] [Algebra ℝ A] (a b : A)
    (haa : a * a = 0) (hc : Commute a b) (n : ℕ) :
    (a + b) ^ (n + 1) = b ^ (n + 1) + ((n + 1 : ℕ) : ℝ) • (a * b ^ n) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    have hz : a * b ^ n * a = 0 := by
      rw [mul_assoc, (hc.pow_right n).eq.symm, ← mul_assoc, haa, zero_mul]
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, hz, smul_zero, add_zero,
      (hc.pow_right (n + 1)).eq.symm, mul_assoc, ← pow_succ]
    push_cast
    module

theorem nilpotent_sum_powers {A : Type*} [Ring A] [Algebra ℝ A] (m : ℕ)
    (a : Fin m → A) (ha : ∀ i, a i * a i = 0) (hc : ∀ i j, Commute (a i) (a j)) :
    (∑ i, a i) ^ m = (m.factorial : ℝ) • (List.ofFn a).prod ∧
      (∑ i, a i) ^ (m + 1) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi := ih (fun i => a i.succ) (fun i => ha i.succ) (fun i j => hc i.succ j.succ)
    have hs : Commute (a 0) (∑ i : Fin m, a i.succ) :=
      Commute.sum_right _ _ _ (fun i _ => hc 0 i.succ)
    rw [Fin.sum_univ_succ]
    constructor
    · rw [square_zero_add_pow _ _ (ha 0) hs m, hi.2, zero_add, hi.1,
        mul_smul_comm, smul_smul, List.ofFn_succ, List.prod_cons, Nat.factorial_succ,
        Nat.cast_mul]
    · rw [square_zero_add_pow _ _ (ha 0) hs (m + 1), hi.2, mul_zero, smul_zero, add_zero,
        pow_succ, hi.2, zero_mul]

theorem creation_pair_square {N : ℕ} (u v : Space N) :
    (creation N u * creation N v) * (creation N u * creation N v) = 0 := by
  have ha := eq_neg_of_add_eq_zero_left (creation_anticommute N v u)
  rw [mul_assoc, ← mul_assoc (creation N v), ha]
  simp only [neg_mul, mul_neg, ← mul_assoc, creation_square, zero_mul, neg_zero]

theorem creation_pairs_commute {N : ℕ} (u v w z : Space N) :
    Commute (creation N u * creation N v) (creation N w * creation N z) :=
  (creation_product_commutes N u v w).mul_right (creation_product_commutes N u v z)

theorem creation_pair_divided_power {N m : ℕ} (u v : Fin m → Space N) :
    (m.factorial : ℝ)⁻¹ • (∑ i, creation N (u i) * creation N (v i)) ^ m =
      (List.ofFn fun i => creation N (u i) * creation N (v i)).prod := by
  rw [(nilpotent_sum_powers m (fun i => creation N (u i) * creation N (v i))
    (fun i => creation_pair_square (u i) (v i)) (fun i j => creation_pairs_commute _ _ _ _)).1,
    smul_smul, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero m)), one_smul]

end GaussianVandermonde
