module
public import Bernoulli.FiniteCauchyBinet
public import Bernoulli.PrefactorTaylor

/-! Finite determinant symmetrization with arbitrary pair indices. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace FiniteDeterminantExpansion

theorem product_expand {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin N) ι ℂ) (B : Matrix ι (Fin N) ℂ) :
    (Matrix.of fun i j => ∑ k, A i k * B k j).det =
      ∑ f : Fin N → ι, (∏ i, A i (f i)) * (Matrix.of fun i j => B (f i) j).det := by
  classical
  let D := (Matrix.detRowAlternating : (Fin N → ℂ) [⋀^Fin N]→ₗ[ℂ] ℂ).toMultilinearMap
  have hrows : (Matrix.of fun i j => ∑ k, A i k * B k j) =
      (fun i => ∑ k, A i k • (fun j => B k j)) := by
    ext i j
    simp [Finset.sum_apply]
  rw [hrows]
  change D (fun i => ∑ k, A i k • (fun j => B k j)) = _
  rw [D.map_sum]
  apply Finset.sum_congr rfl
  intro f _
  exact D.map_smul_univ (fun i => A i (f i)) (fun i j => B (f i) j)

/-- Averaging over all ordered index tuples gives the factor 1/N!,
including N=0. Repeated indices vanish by determinant antisymmetry. -/
theorem symmetrization {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin N) ι ℂ) (B : Matrix ι (Fin N) ℂ) :
    (Matrix.of fun i j => ∑ k, A i k * B k j).det =
      (N.factorial : ℂ)⁻¹ * ∑ f : Fin N → ι,
        (Matrix.of fun i j => A i (f j)).det * (Matrix.of fun i j => B (f i) j).det := by
  classical
  let F (f : Fin N → ι) := (∏ i, A i (f i)) * (Matrix.of fun i j => B (f i) j).det
  have hterm (f : Fin N → ι) (σ : Equiv.Perm (Fin N)) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, A (σ i) (f i)) *
        (Matrix.of fun i j => B (f i) j).det = F (f ∘ σ.symm) := by
    have hrow := Matrix.det_permute σ.symm (Matrix.of fun i j => B (f i) j)
    change (Matrix.of fun i j => B (f (σ.symm i)) j).det = _ at hrow
    simp only [Equiv.Perm.sign_symm] at hrow
    have hprod := σ.symm.prod_comp (fun i => A (σ i) (f i))
    simp only [Equiv.apply_symm_apply] at hprod
    dsimp only [F, Function.comp_apply]
    rw [hrow, hprod]
    ring
  have hsum (σ : Equiv.Perm (Fin N)) : (∑ f : Fin N → ι, F (f ∘ σ.symm)) = ∑ f, F f := by
    let e : (Fin N → ι) ≃ (Fin N → ι) :=
      { toFun := fun f => f ∘ σ.symm
        invFun := fun f => f ∘ σ
        left_inv := by intro f; ext i; simp
        right_inv := by intro f; ext i; simp }
    exact e.sum_comp F
  have havg : (∑ f : Fin N → ι,
        (Matrix.of fun i j => A i (f j)).det * (Matrix.of fun i j => B (f i) j).det) =
      (N.factorial : ℂ) * ∑ f, F f := by
    calc
      _ = ∑ f : Fin N → ι, ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, A (σ i) (f i)) *
            (Matrix.of fun i j => B (f i) j).det := by
        apply Finset.sum_congr rfl
        intro f _
        rw [Matrix.det_apply', Finset.sum_mul]
        rfl
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ f : Fin N → ι,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, A (σ i) (f i)) *
            (Matrix.of fun i j => B (f i) j).det := Finset.sum_comm
      _ = _ := by
        simp_rw [hterm, hsum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
  rw [havg, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero N), one_mul]
  exact product_expand A B

end FiniteDeterminantExpansion
