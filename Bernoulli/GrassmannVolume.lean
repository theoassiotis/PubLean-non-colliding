module
public import Bernoulli.GrassmannIntegration
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Determinant

/-! A continuous top-degree functional on the matrix realization of the
exterior algebra. Products of N creation operators give determinants. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Operator
namespace GaussianVandermonde

noncomputable def volumeSlice (N n : ℕ) : (Space N) [⋀^Fin n]→ₗ[ℝ] ℝ := by
  classical
  exact if h : n = N then h.symm ▸ (Matrix.detRowAlternating (n := Fin N) (R := ℝ)) else 0

theorem volumeSlice_self (N : ℕ) : volumeSlice N N = Matrix.detRowAlternating := by
  simp [volumeSlice]

noncomputable def volumeLift (N : ℕ) : ExteriorAlgebra ℝ (Space N) →ₗ[ℝ] ℝ :=
  ExteriorAlgebra.liftAlternating (volumeSlice N)

theorem volumeLift_iotaMulti (N : ℕ) (v : Fin N → Space N) :
    volumeLift N (ExteriorAlgebra.ιMulti ℝ N v) = (Matrix.of fun i j => v i j).det := by
  rw [volumeLift, ExteriorAlgebra.liftAlternating_apply_ιMulti, volumeSlice_self]
  rfl

theorem exteriorBasis_empty (N : ℕ) : exteriorBasis N ∅ = 1 := by
  rw [exteriorBasis, ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty)]
  change ExteriorAlgebra.ιMulti ℝ 0 _ = 1
  exact ExteriorAlgebra.ιMulti_zero_apply _

noncomputable def volumeLinear (N : ℕ) : GrassmannMatrix N →ₗ[ℝ] ℝ :=
  ∑ s : Finset (Fin N), volumeLift N (exteriorBasis N s) •
    ((LinearMap.proj (∅ : Finset (Fin N)) : (Finset (Fin N) → ℝ) →ₗ[ℝ] ℝ).comp
      (LinearMap.proj s : GrassmannMatrix N →ₗ[ℝ] (Finset (Fin N) → ℝ)))

noncomputable def volumeCLM (N : ℕ) : GrassmannMatrix N →L[ℝ] ℝ :=
  (volumeLinear N).toContinuousLinearMap

theorem volumeCLM_regular (N : ℕ) (x : ExteriorAlgebra ℝ (Space N)) :
    volumeCLM N (regular N x) = volumeLift N x := by
  simp only [volumeCLM, LinearMap.coe_toContinuousLinearMap', volumeLinear,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    smul_eq_mul]
  change (∑ s : Finset (Fin N), volumeLift N (exteriorBasis N s) * regular N x s ∅) = _
  simp only [regular, Algebra.leftMulMatrix_eq_repr_mul, exteriorBasis_empty, mul_one]
  calc
    _ = volumeLift N (∑ s : Finset (Fin N), (exteriorBasis N).repr x s • exteriorBasis N s) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by rw [(exteriorBasis N).sum_repr]

theorem creation_product_regular {N n : ℕ} (v : Fin n → Space N) :
    (List.ofFn fun i => creation N (v i)).prod = regular N (ExteriorAlgebra.ιMulti ℝ n v) := by
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  rfl

theorem volumeCLM_creation_product (N : ℕ) (v : Fin N → Space N) :
    volumeCLM N ((List.ofFn fun i => creation N (v i)).prod) =
      (Matrix.of fun i j => v i j).det := by
  rw [creation_product_regular, volumeCLM_regular, volumeLift_iotaMulti]

end GaussianVandermonde
