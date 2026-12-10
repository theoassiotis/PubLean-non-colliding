module
public import Bernoulli.DeterminantNormalization
public import Bernoulli.DerivativeTaylor
public import Bernoulli.BoundedTupleSum

/-! Lemma 3.9: the exact finite determinant identity (231). Its algebraic
content needs neither asymptotic hypotheses nor a strict starting order. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open FiniteDeterminantExpansion
namespace Inhomogeneous

/-- The summand on the right of (231). The sign is in row i of the first
determinant, as printed in the pinned source. -/
noncomputable def expansionTerm {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (U : Fin N → ℂ) (η : ℕ → Fin N → ℂ) (σ : ℂ) (n k : Fin N → ℕ) : ℂ :=
  (Matrix.of fun i j => (-1 : ℂ) ^ k i *
    (iteratedDeriv (n j + k j) (rho rate (x i)) 0 /
      ((n j).factorial : ℂ) / ((k j).factorial : ℂ))).det *
    (Matrix.of fun i j => U j ^ k i * η (n i) j).det * σ⁻¹ ^ (∑ i, k i)

/-- Equation (231) with the explicit bound 0 <= n_i,k_i <= M.
Any bound M for the finitely many starting positions is valid. -/
theorem lemma_3_9_finite {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (M : ℕ) (hx : ∀ i, x i ≤ M) (u : Fin N → ℂ) (η : ℕ → Fin N → ℂ)
    (σ : ℂ) (hσ : σ ≠ 0) :
    (Matrix.of fun i j => ∑ n ∈ Finset.range (x i + 1),
      iteratedDeriv n (rho rate (x i)) (u j) / (n.factorial : ℂ) * η n j).det =
    (N.factorial : ℂ)⁻¹ * ∑ n : Fin N → Fin (M + 1), ∑ k : Fin N → Fin (M + 1),
      expansionTerm rate x (fun j => -σ * u j) η σ (fun i => (n i).val) (fun i => (k i).val) := by
  classical
  let A : Matrix (Fin N) (Fin (M + 1) × Fin (M + 1)) ℂ := fun i p =>
    iteratedDeriv (p.1.val + p.2.val) (rho rate (x i)) 0 /
      ((p.1.val.factorial : ℂ) * (p.2.val.factorial : ℂ))
  let B : Matrix (Fin (M + 1) × Fin (M + 1)) (Fin N) ℂ := fun p j =>
    u j ^ p.2.val * η p.1.val j
  have hentry : (Matrix.of fun i j => ∑ n ∈ Finset.range (x i + 1),
      iteratedDeriv n (rho rate (x i)) (u j) / (n.factorial : ℂ) * η n j) =
      (Matrix.of fun i j => ∑ p, A i p * B p j) := by
    ext i j
    simp only [Matrix.of_apply]
    convert! rho_weighted_taylor rate (x i) M (hx i) (u j) (fun n => η n j) using 1
    apply Finset.sum_congr rfl
    intro p _
    dsimp [A, B]
    ring
  rw [hentry, symmetrization A B]
  congr 1
  let e := Equiv.arrowProdEquivProdArrow (Fin N)
    (fun _ => Fin (M + 1)) (fun _ => Fin (M + 1))
  rw [← Fintype.sum_prod_type (fun p : (Fin N → Fin (M + 1)) × (Fin N → Fin (M + 1)) =>
    expansionTerm rate x (fun j => -σ * u j) η σ (fun i => (p.1 i).val) (fun i => (p.2 i).val))]
  apply Fintype.sum_equiv e
  intro f
  have hn := normalization (Matrix.of fun i j => A i (f j)) u η
    (fun i => (f i).1.val) (fun i => (f i).2.val) σ hσ
  change _ = expansionTerm rate x (fun j => -σ * u j) η σ
    (fun i => (f i).1.val) (fun i => (f i).2.val)
  simpa only [expansionTerm, A, B, Matrix.of_apply, div_mul_eq_div_div] using hn

/-- The derivative determinant vanishes if any pair index has total degree
above all starting sites. This proves finite support of the paper's sum. -/
theorem expansionTerm_eq_zero {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (U : Fin N → ℂ) (η : ℕ → Fin N → ℂ) (σ : ℂ) (n k : Fin N → ℕ)
    (j : Fin N) (hj : ∀ i, x i < n j + k j) :
    expansionTerm rate x U η σ n k = 0 := by
  have hd : (Matrix.of fun i j => (-1 : ℂ) ^ k i *
      (iteratedDeriv (n j + k j) (rho rate (x i)) 0 /
        ((n j).factorial : ℂ) / ((k j).factorial : ℂ))).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    simp [rho_derivative_eq_zero rate (x i) (n j + k j) (hj i)]
  simp only [expansionTerm, hd, zero_mul]

/-- The natural tuple notation in (231) is an actual finite-support sum,
equal to the explicitly bounded finite sum. -/
theorem expansion_sum_finite {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (M : ℕ) (hx : ∀ i, x i ≤ M) (U : Fin N → ℂ) (η : ℕ → Fin N → ℂ) (σ : ℂ) :
    (∑' n : Fin N → ℕ, ∑' k : Fin N → ℕ, expansionTerm rate x U η σ n k) =
      ∑ n : Fin N → Fin (M + 1), ∑ k : Fin N → Fin (M + 1),
        expansionTerm rate x U η σ (fun i => (n i).val) (fun i => (k i).val) := by
  rw [tsum_bounded_tuples M (fun n => ∑' k, expansionTerm rate x U η σ n k) (by
    intro n hn
    obtain ⟨j, hj⟩ := hn
    have hz (k : Fin N → ℕ) : expansionTerm rate x U η σ n k = 0 :=
      expansionTerm_eq_zero rate x U η σ n k j (fun i => by have := hx i; omega)
    simp only [hz, tsum_zero])]
  apply Finset.sum_congr rfl
  intro n _
  apply tsum_bounded_tuples M
  intro k hk
  obtain ⟨j, hj⟩ := hk
  exact expansionTerm_eq_zero rate x U η σ (fun i => (n i).val) k j
    (fun i => by have := hx i; omega)

/-- Lemma 3.9, equation (231), with the paper's unrestricted natural tuple
indices. All rearrangements are justified by the preceding finite support. -/
theorem lemma_3_9 {N : ℕ} (rate : ℕ → ℝ) (x : Fin N → ℕ)
    (u : Fin N → ℂ) (η : ℕ → Fin N → ℂ) (σ : ℂ) (hσ : σ ≠ 0) :
    (Matrix.of fun i j => ∑ n ∈ Finset.range (x i + 1),
      iteratedDeriv n (rho rate (x i)) (u j) / (n.factorial : ℂ) * η n j).det =
    (N.factorial : ℂ)⁻¹ * ∑' n : Fin N → ℕ, ∑' k : Fin N → ℕ,
      expansionTerm rate x (fun j => -σ * u j) η σ n k := by
  classical
  let M := Finset.univ.sup x
  have hx (i : Fin N) : x i ≤ M := Finset.le_sup (Finset.mem_univ i)
  rw [expansion_sum_finite rate x M hx]
  exact lemma_3_9_finite rate x M hx u η σ hσ

end Inhomogeneous
