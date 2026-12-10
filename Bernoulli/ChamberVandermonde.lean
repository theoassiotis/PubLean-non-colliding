module
public import Bernoulli.PolynomialGaussianTest
public import Bernoulli.LeadingIndexFamilies

/-! The chamber-restricted Vandermonde is a product of positive parts of
linear gaps. This proves its regularity across the chamber boundary. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set
open scoped NNReal
namespace CollisionTail

noncomputable def vandermonde {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (Matrix.vandermonde (fun i => u i)).det

noncomputable def positiveGap {N : ℕ} (i j : Fin N) (u : EuclideanSpace ℝ (Fin N)) : ℂ :=
  (max 0 (u j - u i) : ℝ)

noncomputable def positiveGap_test {N : ℕ} (i j : Fin N) : PolynomialGaussianTest (positiveGap i j) 1 where
  continuous := by unfold positiveGap; fun_prop
  C := 2
  positive := by norm_num
  bound := by
    intro R hR v hv
    have hi : |v i| ≤ R := (show |v i| ≤ ‖v‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i).trans hv
    have hj : |v j| ≤ R := (show |v j| ≤ ‖v‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j).trans hv
    simp only [positiveGap, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ max 0 (v j - v i) from le_max_left _ _), pow_one]
    apply max_le (by linarith)
    linarith [(abs_le.mp hi).1, (abs_le.mp hj).2]
  lipschitz := by
    intro R hR v w _ _
    have hi : |v i - w i| ≤ ‖v - w‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (v - w) i
    have hj : |v j - w j| ≤ ‖v - w‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (v - w) j
    have hh := abs_max_sub_max_le_max 0 (v j - v i) 0 (w j - w i)
    simp only [sub_self, abs_zero] at hh
    have hh' : |max 0 (v j - v i) - max 0 (w j - w i)| ≤
        |v j - v i - (w j - w i)| := hh.trans (max_le (abs_nonneg _) le_rfl)
    have he : v j - v i - (w j - w i) = (v j - w j) - (v i - w i) := by ring
    rw [he] at hh'
    have hb := hh'.trans (abs_sub _ _)
    have hr := mul_le_mul_of_nonneg_right hR (norm_nonneg (v - w))
    simp only [positiveGap, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, pow_one]
    nlinarith

noncomputable def chamberVandermonde {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, positiveGap i j u

noncomputable def chamberVandermonde_polynomial_test (N : ℕ) :
    PolynomialGaussianTest (chamberVandermonde (N := N))
      (∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, 1) := by
  exact PolynomialGaussianTest.prod Finset.univ
    (fun i u => ∏ j ∈ Finset.Ioi i, positiveGap i j u)
    (fun i => ∑ _j ∈ Finset.Ioi i, 1)
    (fun i _ => PolynomialGaussianTest.prod (Finset.Ioi i) (positiveGap i) (fun _ => 1)
      (fun j _ => positiveGap_test i j))

/-- Exact indicator identity, also for N=0 and N=1, where the chamber is all
of the space. It uses strict ordering, not merely nonnegative Vandermonde. -/
theorem chamberVandermonde_eq {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    chamberVandermonde u = if StrictMono (fun i => u i) then (vandermonde u : ℂ) else 0 := by
  classical
  by_cases hu : StrictMono (fun i => u i)
  · rw [ite_eq_left hu, vandermonde, Matrix.det_vandermonde]
    simp only [Complex.ofReal_prod, Complex.ofReal_sub]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j hj
    have hp : 0 ≤ u j - u i := sub_nonneg.mpr (hu (Finset.mem_Ioi.mp hj)).le
    simp only [positiveGap, max_eq_right hp, Complex.ofReal_sub]
  · rw [ite_eq_right hu]
    have hex : ∃ i j : Fin N, i < j ∧ u j ≤ u i := by
      by_contra h
      push Not at h
      exact hu (fun i j hij => h i j hij)
    obtain ⟨i, j, hij, hji⟩ := hex
    unfold chamberVandermonde
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij)
    simp only [positiveGap, max_eq_left (sub_nonpos.mpr hji), Complex.ofReal_zero]

/-- The observable H_F in Step 5 of Proposition 3.10 belongs to the full
Proposition 3.5 test class, including across the Weyl-chamber boundary. -/
noncomputable def chamberVandermonde_gaussianTest {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    GaussianTest (fun u => chamberVandermonde u * (F u : ℂ)) :=
  ((chamberVandermonde_polynomial_test N).mul
    (PolynomialGaussianTest.of_bounded_lipschitz F B L hB hL)).gaussianTest

end CollisionTail
