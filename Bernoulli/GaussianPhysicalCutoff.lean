module
public import Bernoulli.GaussianDensityCharacteristic

/-! A concrete Lipschitz physical-space cutoff for Proposition 3.5. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

noncomputable def physicalCutoff {N : ℕ} (A : ℝ) (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  min 1 (max 0 (2 - ‖v‖ / A))

 theorem physicalCutoff_nonneg {N : ℕ} (A : ℝ) (v : EuclideanSpace ℝ (Fin N)) : 0 ≤ physicalCutoff A v := by
  unfold physicalCutoff
  exact le_min (by norm_num) (le_max_left _ _)
 theorem physicalCutoff_le_one {N : ℕ} (A : ℝ) (v : EuclideanSpace ℝ (Fin N)) : physicalCutoff A v ≤ 1 := min_le_left _ _
 theorem physicalCutoff_one {N : ℕ} (A : ℝ) (hA : 0 < A) (v : EuclideanSpace ℝ (Fin N)) (hv : ‖v‖ ≤ A) :
    physicalCutoff A v = 1 := by
  unfold physicalCutoff
  apply min_eq_left
  have hd : ‖v‖ / A ≤ 1 := (div_le_one hA).mpr hv
  exact le_trans (by linarith : (1 : ℝ) ≤ 2 - ‖v‖ / A) (le_max_right _ _)
 theorem physicalCutoff_zero {N : ℕ} (A : ℝ) (hA : 0 < A) (v : EuclideanSpace ℝ (Fin N)) (hv : 2 * A ≤ ‖v‖) :
    physicalCutoff A v = 0 := by
  unfold physicalCutoff
  have hd : 2 ≤ ‖v‖ / A := (le_div_iff₀ hA).mpr hv
  rw [max_eq_left (by linarith)]
  norm_num
 theorem physicalCutoff_continuous {N : ℕ} (A : ℝ) : Continuous (physicalCutoff (N := N) A) := by
  unfold physicalCutoff
  fun_prop

 theorem physicalCutoff_lipschitz {N : ℕ} (A : ℝ) (hA : 0 < A)
    (v w : EuclideanSpace ℝ (Fin N)) : |physicalCutoff A v - physicalCutoff A w| ≤ ‖v - w‖ / A := by
  have hl : LipschitzWith 1 (fun x : ℝ => min 1 (max 0 x)) :=
    ((LipschitzWith.id (α := ℝ)).const_max 0).const_min 1
  have hh := hl.dist_le_mul (2 - ‖v‖ / A) (2 - ‖w‖ / A)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hh
  have he : |(2 - ‖v‖ / A) - (2 - ‖w‖ / A)| = |‖v‖ - ‖w‖| / A := by
    have he₁ : (2 - ‖v‖ / A) - (2 - ‖w‖ / A) = -( (‖v‖ - ‖w‖) / A) := by ring
    rw [he₁, abs_neg, abs_div, abs_of_pos hA]
  rw [he] at hh
  exact hh.trans (div_le_div_of_nonneg_right (abs_norm_sub_norm_le v w) hA.le)

noncomputable def cutoffObservable {N : ℕ} (H : EuclideanSpace ℝ (Fin N) → ℂ) (A : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) : ℂ := H v * (physicalCutoff A v : ℂ)

 theorem GaussianTest.cutoff_norm_bound {N : ℕ} {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH : GaussianTest H) (A : ℝ) (hA : 1 ≤ A) (v : EuclideanSpace ℝ (Fin N)) :
    ‖cutoffObservable H A v‖ ≤ hH.C * (1 + (2 * A) ^ hH.q) := by
  have hAp : 0 < A := by linarith
  by_cases hv : 2 * A ≤ ‖v‖
  · rw [cutoffObservable, physicalCutoff_zero A hAp v hv, Complex.ofReal_zero, mul_zero, norm_zero]
    have := hH.C_pos
    positivity
  · unfold cutoffObservable
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (physicalCutoff_nonneg A v)]
    have hh := mul_le_mul_of_nonneg_left (physicalCutoff_le_one A v) (norm_nonneg (H v))
    simp only [mul_one] at hh
    apply hh.trans ((hH.growth v).trans _)
    apply mul_le_mul_of_nonneg_left _ hH.C_pos.le
    exact add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg _) (le_of_not_ge hv) hH.q_nonneg)

 theorem GaussianTest.cutoff_lipschitz {N : ℕ} {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH : GaussianTest H) (A : ℝ) (hA : 1 ≤ A) (v w : EuclideanSpace ℝ (Fin N)) :
    ‖cutoffObservable H A v - cutoffObservable H A w‖ ≤
      (2 * hH.C * (1 + (2 * A) ^ hH.q)) * ‖v - w‖ := by
  have hAp : 0 < A := by linarith
  let C := hH.C * (1 + (2 * A) ^ hH.q)
  have hC : 0 ≤ C := by dsimp [C]; have := hH.C_pos; positivity
  have ordered (v w : EuclideanSpace ℝ (Fin N))
      (ho : physicalCutoff A w ≤ physicalCutoff A v) :
      ‖cutoffObservable H A v - cutoffObservable H A w‖ ≤ 2 * C * ‖v - w‖ := by
    by_cases hv₀ : physicalCutoff A v = 0
    · have hw₀ : physicalCutoff A w = 0 := le_antisymm (by simpa only [hv₀] using ho) (physicalCutoff_nonneg A w)
      simp only [cutoffObservable, hv₀, hw₀, Complex.ofReal_zero, mul_zero, sub_self, norm_zero]
      positivity
    have hv : ‖v‖ ≤ 2 * A := by
      by_contra hh
      exact hv₀ (physicalCutoff_zero A hAp v (le_of_not_ge hh))
    have hHv : ‖H v‖ ≤ C := (hH.growth v).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg _) hv hH.q_nonneg)) hH.C_pos.le)
    have hfirst : ‖(H v - H w) * (physicalCutoff A w : ℂ)‖ ≤ C * ‖v - w‖ := by
      by_cases hw₀ : physicalCutoff A w = 0
      · rw [hw₀, Complex.ofReal_zero, mul_zero, norm_zero]
        positivity
      have hw : ‖w‖ ≤ 2 * A := by
        by_contra hh
        exact hw₀ (physicalCutoff_zero A hAp w (le_of_not_ge hh))
      have hl := hH.local_lipschitz (2 * A) (by linarith) v w (max_le hv hw)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (physicalCutoff_nonneg A w)]
      have hh := mul_le_mul_of_nonneg_left (physicalCutoff_le_one A w) (norm_nonneg (H v - H w))
      have hh₁ : ‖H v - H w‖ * physicalCutoff A w ≤ ‖H v - H w‖ := by simpa only [mul_one] using hh
      exact hh₁.trans hl
    have hsecond : ‖H v * ((physicalCutoff A v - physicalCutoff A w : ℝ) : ℂ)‖ ≤ C * ‖v - w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hh := mul_le_mul hHv (physicalCutoff_lipschitz A hAp v w) (abs_nonneg _) hC
      have hd : ‖v - w‖ / A ≤ ‖v - w‖ := div_le_self (norm_nonneg _) hA
      exact hh.trans (mul_le_mul_of_nonneg_left hd hC)
    have he : cutoffObservable H A v - cutoffObservable H A w =
        (H v - H w) * (physicalCutoff A w : ℂ) + H v * ((physicalCutoff A v - physicalCutoff A w : ℝ) : ℂ) := by
      unfold cutoffObservable
      push_cast
      ring
    rw [he]
    exact (norm_add_le _ _).trans (by linarith)
  by_cases ho : physicalCutoff A w ≤ physicalCutoff A v
  · exact (ordered v w ho).trans_eq (by dsimp [C]; ring)
  · have hh := ordered w v (le_of_not_ge ho)
    rw [norm_sub_rev (cutoffObservable H A w), norm_sub_rev w] at hh
    exact hh.trans_eq (by dsimp [C]; ring)

end CollisionTail
