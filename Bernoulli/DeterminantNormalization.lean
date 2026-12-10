module
public import Bernoulli.DeterminantSymmetrization

/-! The exact signs and normalization powers at the last step of (231). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace FiniteDeterminantExpansion

theorem normalization {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (u : Fin N → ℂ) (η : ℕ → Fin N → ℂ) (n k : Fin N → ℕ)
    (σ : ℂ) (hσ : σ ≠ 0) :
    A.det * (Matrix.of fun i j => u j ^ k i * η (n i) j).det =
      (Matrix.of fun i j => (-1 : ℂ) ^ k i * A i j).det *
        (Matrix.of fun i j => (-σ * u j) ^ k i * η (n i) j).det *
          σ⁻¹ ^ (∑ i, k i) := by
  classical
  have hu (j : Fin N) : u j = (-1 : ℂ) * σ⁻¹ * (-σ * u j) := by
    field_simp
  have hB : (Matrix.of fun i j => u j ^ k i * η (n i) j) =
      (Matrix.of fun i j => ((-1 : ℂ) ^ k i * σ⁻¹ ^ k i) *
        ((-σ * u j) ^ k i * η (n i) j)) := by
    ext i j
    simp only [Matrix.of_apply]
    conv_lhs => rw [hu j]
    simp only [mul_pow]
    ring
  rw [hB, Matrix.det_mul_column, Matrix.det_mul_column, Finset.prod_mul_distrib]
  simp only [Finset.prod_pow_eq_pow_sum]
  change A.det * ((-1 : ℂ) ^ (∑ i, k i) * σ⁻¹ ^ (∑ i, k i) *
    (Matrix.of fun i j => (-σ * u j) ^ k i * η (n i) j).det) = _
  ring

end FiniteDeterminantExpansion
