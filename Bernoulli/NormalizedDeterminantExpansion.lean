module
public import Bernoulli.LeadingVandermonde
public import Bernoulli.ScaledCoefficientLimit
public import Bernoulli.DeterminantError

/-! Normalized pair-index terms and their exact lowest-degree part. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous
namespace CollisionTail

noncomputable def derivativeDet {N : ℕ} (rate : ℕ → ℝ) (x n k : Fin N → ℕ) : ℂ :=
  (Matrix.of fun i j => (-1 : ℂ) ^ k i *
    (iteratedDeriv (n j + k j) (rho rate (x i)) 0 /
      ((n j).factorial : ℂ) / ((k j).factorial : ℂ))).det

noncomputable def normalizedTerm {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (U : Fin N → ℂ) (b : ℕ → Fin N → ℂ) (a : ℂ) (n k : Fin N → ℕ) : ℂ :=
  derivativeDet rate x n k * (Matrix.of fun i j => U j ^ k i * b (n i) j).det *
    a ^ (∑ i, (n i + k i))

theorem normalizedTerm_eq {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (U : Fin N → ℂ) (η : ℕ → Fin N → ℂ) (s : ℂ) (hs : s ≠ 0) (n k : Fin N → ℕ) :
    expansionTerm rate x U η s n k =
      normalizedTerm rate x U (fun n j => s ^ n * η n j) s⁻¹ n k := by
  classical
  have hr : (Matrix.of fun i j => U j ^ k i * η (n i) j) =
      (Matrix.of fun i j => s⁻¹ ^ n i * (U j ^ k i * (s ^ n i * η (n i) j))) := by
    ext i j
    simp only [Matrix.of_apply, inv_pow]
    field_simp
  change derivativeDet rate x n k * _ * _ = _
  rw [hr, Matrix.det_mul_column]
  simp only [normalizedTerm, Finset.sum_add_distrib, pow_add, Finset.prod_pow_eq_pow_sum]
  change derivativeDet rate x n k * (s⁻¹ ^ (∑ i, n i) *
    (Matrix.of fun i j => U j ^ k i * (s ^ n i * η (n i) j)).det) * s⁻¹ ^ (∑ i, k i) = _
  ring

theorem derivativeDet_zero_of_repeated {N : ℕ} (rate : ℕ → ℝ) (x n k : Fin N → ℕ)
    (hrep : ¬Function.Injective (fun i => n i + k i)) : derivativeDet rate x n k = 0 := by
  classical
  have hd : (Matrix.of fun i j => iteratedDeriv (n j + k j) (rho rate (x i)) 0).det = 0 := by
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hrep
    exact Matrix.det_zero_of_column_eq hne (fun l => by simp [hij])
  have hA : (Matrix.of fun i j => (-1 : ℂ) ^ k i *
      (iteratedDeriv (n j + k j) (rho rate (x i)) 0 /
        ((n j).factorial : ℂ) / ((k j).factorial : ℂ))) =
    (Matrix.of fun i j => (-1 : ℂ) ^ k i *
      (Matrix.of fun i j => (((n j).factorial : ℂ)⁻¹ * ((k j).factorial : ℂ)⁻¹) *
        iteratedDeriv (n j + k j) (rho rate (x i)) 0) i j) := by
    ext i j
    simp only [Matrix.of_apply, div_eq_mul_inv]
    ring
  unfold derivativeDet
  rw [hA, Matrix.det_mul_column, Matrix.det_mul_row]
  change _ * (_ * (Matrix.of fun i j => iteratedDeriv (n j + k j) (rho rate (x i)) 0).det) = 0
  rw [hd, mul_zero, mul_zero]

theorem constant_power_det_zero {N : ℕ} (U : Fin N → ℂ) (c : ℕ → ℂ) (n k : Fin N → ℕ)
    (hk : ¬Function.Injective k) : (Matrix.of fun i j => U j ^ k i * c (n i)).det = 0 := by
  have hM : (Matrix.of fun i j => U j ^ k i * c (n i)) =
      (Matrix.of fun i j => c (n i) * (Matrix.of fun i j => U j ^ k i) i j) := by
    ext i j
    simp only [Matrix.of_apply]
    ring
  rw [hM, Matrix.det_mul_column]
  have hz : (Matrix.of fun i j => U j ^ k i).det = 0 := by
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hk
    exact Matrix.det_zero_of_row_eq hne (by funext l; simp [hij])
  change _ * (Matrix.of fun i j => U j ^ k i).det = 0
  rw [hz, mul_zero]

theorem minimum_degree_classification {N : ℕ} (n k : Fin N → ℕ)
    (hk : Function.Injective k) (he : (∑ i, (n i + k i)) = collisionDegree N) :
    (∀ i, n i = 0) ∧ ∃ σ : Equiv.Perm (Fin N), ∀ i, k i = (σ i).val := by
  have hl := injective_sum_lower k hk
  have hn : (∑ i, n i) = 0 := by rw [Finset.sum_add_distrib] at he; omega
  have hn₀ (i : Fin N) : n i = 0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ (_ : _ ∈ Finset.univ) => Nat.zero_le _)).mp hn i (Finset.mem_univ i)
  refine ⟨hn₀, injective_sum_eq_degree k hk ?_⟩
  simpa only [hn₀, zero_add] using he

noncomputable def minimalTerm {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (U : Fin N → ℂ) (c : ℕ → ℂ) (n k : Fin N → ℕ) : ℂ :=
  if (∑ i, (n i + k i)) = collisionDegree N then
    derivativeDet rate x n k * (Matrix.of fun i j => U j ^ k i * c (n i)).det else 0

theorem minimalTerm_leading {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (U : Fin N → ℂ) (c : ℕ → ℂ) (hc : c 0 = 1) (σ : Equiv.Perm (Fin N)) :
    minimalTerm rate x U c (fun _ => 0) (fun i => (σ i).val) =
      (h rate x : ℂ) * (Matrix.vandermonde U).det := by
  have hs : (∑ i, (0 + (σ i).val)) = collisionDegree N := by
    simpa only [zero_add, collisionDegree] using Equiv.sum_comp (σ : Fin N ≃ Fin N) (fun i => i.val)
  have hh := leading_expansionTerm rate x U c hc 1 σ
  simpa only [minimalTerm, ite_eq_left hs, expansionTerm, derivativeDet,
    inv_one, one_pow, mul_one] using hh

end CollisionTail
