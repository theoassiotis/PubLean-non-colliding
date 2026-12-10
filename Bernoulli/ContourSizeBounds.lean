module
public import Bernoulli.LocalContourMoments
public import Bernoulli.SpliceWinding

/-! Explicit bounds for rho, local velocities, and the spliced contour. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Inhomogeneous
namespace Saddle

theorem rho_norm_le (rate : ℕ → ℝ) (L R : ℝ) (hL : 0 < L)
    (hr : ∀ k, L ≤ rate k) (x : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖rho rate x z‖ ≤ (1 + R / L) ^ x := by
  rw [rho, norm_prod]
  calc
    _ ≤ ∏ k ∈ Finset.range x, (1 + R / L) := by
      apply Finset.prod_le_prod₀
      · intro k _; exact norm_nonneg _
      · intro k _
        have hk : 0 < rate k := hL.trans_le (hr k)
        have hh := norm_sub_le (1 : ℂ) (z / (rate k : ℂ))
        rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk] at hh
        exact hh.trans (add_le_add le_rfl ((div_le_div_of_nonneg_right hz hk.le).trans (div_le_div_of_nonneg_left (le_trans (norm_nonneg z) hz) hL (hr k))))
    _ = _ := by simp

theorem velocity_norm_le (f : ℂ → ℂ) (u x K : ℝ) (hK : 0 ≤ K) (hx : |x| ≤ 1)
    (hχ : |LocalDescent.correctionSlope f (u : ℂ) x| ≤ K * |x|) :
    ‖LocalDescent.velocity f u x‖ ≤ 1 + K := by
  have hh := norm_add_le I (LocalDescent.correctionSlope f (u : ℂ) x : ℂ)
  rw [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh.trans (by nlinarith)

theorem circleVelocity_norm (c R a : ℝ) : ‖Splice.circleVelocity c R a‖ = |R| := by
  rw [Splice.circleVelocity_eq, norm_neg, norm_mul, Complex.norm_I, mul_one,
    norm_circleMap_zero]

theorem circle_norm_le (c R a : ℝ) (hR : 0 ≤ R) : ‖Descent.circle c R a‖ ≤ |c| + 3 * R := by
  have h₁ := norm_add_le (c : ℂ) ((R : ℂ) * (1 - (Real.cos a : ℂ) + I * (Real.sin a : ℂ)))
  have h₂ := norm_add_le (1 - (Real.cos a : ℂ)) (I * (Real.sin a : ℂ))
  have h₃ := norm_sub_le (1 : ℂ) (Real.cos a : ℂ)
  simp only [norm_mul, norm_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    one_mul, abs_of_nonneg hR] at h₁ h₂ h₃
  have hsin : |Real.sin a| ≤ 1 := Real.abs_sin_le_one a
  have hcos : |Real.cos a| ≤ 1 := Real.abs_cos_le_one a
  exact h₁.trans (by nlinarith)

theorem splice_norm_le (f : ℂ → ℂ) (u R θ U K : ℝ) (hR : 0 ≤ R)
    (hu : |u| ≤ U) (hK : 0 ≤ K) (hφ : |Splice.phi R θ| ≤ 1)
    (hχ : |LocalDescent.correction f (u : ℂ) (Splice.phi R θ)| ≤ K * |Splice.phi R θ| ^ 2)
    (hblue : ∀ x ∈ Icc (-Splice.phi R θ) (Splice.phi R θ),
      |LocalDescent.correction f (u : ℂ) x| ≤ K * |x| ^ 2) :
    ∀ z ∈ (LocalDescent.curve f u '' Icc (-Splice.phi R θ) (Splice.phi R θ)) ∪
      (Descent.circle (Splice.center f u R θ) R '' Icc (θ - 2 * Real.pi) (-θ)),
      ‖z‖ ≤ U + (1 + K) + 5 * R := by
  have hφsq : |Splice.phi R θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Splice.phi R θ)]
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩ | ⟨a, _, rfl⟩
  · have hax : |x| ≤ 1 := (abs_le.mpr hx).trans ((le_abs_self _).trans hφ)
    have hd := LocalDescent.curve_distance f u x K hK hax (hblue x hx)
    have ht := norm_add_le (LocalDescent.curve f u x - (u : ℂ)) (u : ℂ)
    simp only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at ht
    nlinarith
  · have hc : |Splice.center f u R θ| ≤ U + K + 2 * R := by
      have hh := abs_sub (u + LocalDescent.correction f (u : ℂ) (Splice.phi R θ)) (R * (1 - Real.cos θ))
      have hj := abs_add_le u (LocalDescent.correction f (u : ℂ) (Splice.phi R θ))
      have hcos : |1 - Real.cos θ| ≤ 2 := by
        rw [abs_of_nonneg (by linarith [Real.cos_le_one θ])]
        linarith [Real.neg_one_le_cos θ]
      rw [abs_mul, abs_of_nonneg hR] at hh
      dsimp [Splice.center]
      nlinarith
    exact (circle_norm_le _ R a hR).trans (by linarith)

end Saddle
