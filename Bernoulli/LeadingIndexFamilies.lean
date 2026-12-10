module
public import Bernoulli.Lemma39
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Vandermonde

/-! Cancellation and the minimum degree of contributing index families
in Step 3 of Proposition 3.10. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous
namespace CollisionTail

def collisionDegree (N : ℕ) : ℕ := ∑ i : Fin N, i.val

theorem strictMono_fin_nat_lower {N : ℕ} (a : Fin N → ℕ) (ha : StrictMono a)
    (i : Fin N) : i.val ≤ a i := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (ha (show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

theorem injective_sum_lower {N : ℕ} (a : Fin N → ℕ) (ha : Function.Injective a) :
    collisionDegree N ≤ ∑ i, a i := by
  let σ := Tuple.sort a
  have hs : StrictMono (a ∘ σ) :=
    (Tuple.monotone_sort a).strictMono_of_injective (ha.comp σ.injective)
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => strictMono_fin_nat_lower _ hs i)
  simp only [Function.comp_apply] at hh
  rw [Equiv.sum_comp (σ : Fin N ≃ Fin N) a] at hh
  exact hh

theorem injective_sum_eq_degree {N : ℕ} (a : Fin N → ℕ) (ha : Function.Injective a)
    (he : (∑ i, a i) = collisionDegree N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, a i = (σ i).val := by
  classical
  let τ := Tuple.sort a
  have hs : StrictMono (a ∘ τ) :=
    (Tuple.monotone_sort a).strictMono_of_injective (ha.comp τ.injective)
  have hb (i : Fin N) : i.val ≤ a (τ i) := strictMono_fin_nat_lower _ hs i
  have hsum : (∑ i, a (τ i)) = ∑ i : Fin N, i.val := (Equiv.sum_comp (τ : Fin N ≃ Fin N) a).trans he
  have hpoint (i : Fin N) : a (τ i) = i.val := by
    by_contra hne
    have hlt : i.val < a (τ i) := lt_of_le_of_ne (hb i) (Ne.symm hne)
    have hh := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hb j)
      ⟨i, Finset.mem_univ i, hlt⟩
    omega
  refine ⟨τ.symm, fun i => ?_⟩
  simpa only [Equiv.apply_symm_apply] using hpoint (τ.symm i)

/-- Removing the nonzero factorial column factors exposes equal derivative
columns whenever two total degrees coincide. -/
theorem expansionTerm_zero_of_repeated_degree {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (U : Fin N → ℂ) (η : ℕ → Fin N → ℂ) (σ : ℂ) (n k : Fin N → ℕ)
    (hrep : ¬Function.Injective (fun i => n i + k i)) :
    expansionTerm rate x U η σ n k = 0 := by
  classical
  have hd : (Matrix.of fun i j => iteratedDeriv (n j + k j) (rho rate (x i)) 0).det = 0 := by
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hrep
    exact Matrix.det_zero_of_column_eq hne (fun l => by simp [hij])
  have hfact : (Matrix.of fun i j => (-1 : ℂ) ^ k i *
      (iteratedDeriv (n j + k j) (rho rate (x i)) 0 /
        ((n j).factorial : ℂ) / ((k j).factorial : ℂ))).det = 0 := by
    have hA : (Matrix.of fun i j => (-1 : ℂ) ^ k i *
        (iteratedDeriv (n j + k j) (rho rate (x i)) 0 /
          ((n j).factorial : ℂ) / ((k j).factorial : ℂ))) =
      (Matrix.of fun i j => (-1 : ℂ) ^ k i *
        (Matrix.of fun i j => (((n j).factorial : ℂ)⁻¹ * ((k j).factorial : ℂ)⁻¹) *
          iteratedDeriv (n j + k j) (rho rate (x i)) 0) i j) := by
      ext i j
      simp only [Matrix.of_apply, div_eq_mul_inv]
      ring
    rw [hA, Matrix.det_mul_column, Matrix.det_mul_row]
    change (∏ i, (-1 : ℂ) ^ k i) * ((∏ j, (((n j).factorial : ℂ)⁻¹ * ((k j).factorial : ℂ)⁻¹)) *
      (Matrix.of fun i j => iteratedDeriv (n j + k j) (rho rate (x i)) 0).det) = 0
    rw [hd, mul_zero, mul_zero]
  simp only [expansionTerm, hfact, zero_mul]

def parityDegree {N : ℕ} (n k : Fin N → ℕ) : ℕ :=
  ∑ i, (k i + n i + if Odd (n i) then 1 else 0)

theorem contributing_degree_lower {N : ℕ} (n k : Fin N → ℕ)
    (h : Function.Injective (fun i => n i + k i)) :
    collisionDegree N ≤ parityDegree n k := by
  apply (injective_sum_lower _ h).trans
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

/-- Equality of the total degree and distinct monomial degrees force all
derivative indices to be zero, and the powers to be a permutation of 0,...,N-1. -/
theorem leading_family_classification {N : ℕ} (n k : Fin N → ℕ)
    (_h : Function.Injective (fun i => n i + k i)) (hk : Function.Injective k)
    (he : parityDegree n k = collisionDegree N) :
    (∀ i, n i = 0) ∧ ∃ σ : Equiv.Perm (Fin N), ∀ i, k i = (σ i).val := by
  have htot : (∑ i, (n i + k i)) ≤ parityDegree n k := by
    change (∑ i, (n i + k i)) ≤ ∑ i, (k i + n i + if Odd (n i) then 1 else 0)
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> omega
  have hkl := injective_sum_lower k hk
  have hsum : (∑ i, n i) = 0 := by
    rw [Finset.sum_add_distrib] at htot
    omega
  have hn (i : Fin N) : n i = 0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ (_ : _ ∈ Finset.univ) => Nat.zero_le _)).mp hsum i (Finset.mem_univ i)
  refine ⟨hn, injective_sum_eq_degree k hk ?_⟩
  simpa only [parityDegree, hn, add_zero, Nat.not_odd_zero, ite_false] using he

end CollisionTail
