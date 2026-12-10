module
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic

/-! A finite matrix realization of the exterior algebra. It provides a
complete normed target for the ordered Gaussian integration argument. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Operator
namespace GaussianVandermonde

abbrev Space (N : ℕ) := Fin N → ℝ
abbrev GrassmannMatrix (N : ℕ) := Matrix (Finset (Fin N)) (Finset (Fin N)) ℝ

noncomputable def exteriorBasis (N : ℕ) :
    Module.Basis (Finset (Fin N)) ℝ (ExteriorAlgebra ℝ (Space N)) :=
  (Pi.basisFun ℝ (Fin N)).ExteriorAlgebra

noncomputable def regular (N : ℕ) : ExteriorAlgebra ℝ (Space N) →ₐ[ℝ] GrassmannMatrix N :=
  Algebra.leftMulMatrix (exteriorBasis N)

noncomputable def creation (N : ℕ) : Space N →ₗ[ℝ] GrassmannMatrix N :=
  (regular N).toLinearMap.comp (ExteriorAlgebra.ι ℝ)

theorem creation_square (N : ℕ) (v : Space N) : creation N v * creation N v = 0 := by
  change regular N (ExteriorAlgebra.ι ℝ v) * regular N (ExteriorAlgebra.ι ℝ v) = 0
  rw [← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]

theorem creation_anticommute (N : ℕ) (u v : Space N) :
    creation N u * creation N v + creation N v * creation N u = 0 := by
  change regular N (ExteriorAlgebra.ι ℝ u) * regular N (ExteriorAlgebra.ι ℝ v) +
    regular N (ExteriorAlgebra.ι ℝ v) * regular N (ExteriorAlgebra.ι ℝ u) = 0
  have he := congrArg (regular N) (ExteriorAlgebra.ι_add_mul_swap u v)
  simpa only [map_add, map_mul, map_zero] using he

theorem creation_product_commutes (N : ℕ) (u v w : Space N) :
    Commute (creation N u * creation N v) (creation N w) := by
  have hv := eq_neg_of_add_eq_zero_left (creation_anticommute N v w)
  have hu := eq_neg_of_add_eq_zero_left (creation_anticommute N u w)
  change (creation N u * creation N v) * creation N w = creation N w * (creation N u * creation N v)
  rw [mul_assoc, hv]
  calc
    _ = -(creation N u * creation N w) * creation N v := by noncomm_ring
    _ = _ := by rw [hu]; noncomm_ring

noncomputable def basisVector (N : ℕ) (i : Fin N) : Space N := Pi.single i 1

end GaussianVandermonde
