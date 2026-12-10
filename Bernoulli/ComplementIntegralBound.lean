module
public import Bernoulli.SpliceKernelDecomposition
public import Bernoulli.DecouplingGeometry

/-! The explicit complementary-contour bound (132), with branch-free weights
so that zero Bernoulli factors require no exclusion. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set MeasureTheory Inhomogeneous
namespace Saddle

noncomputable def contourRadius (U K R : ℝ) : ℝ := U + (1 + K) + 5 * R
noncomputable def contourLength (K R θ : ℝ) : ℝ := 2 * (1 + K) * Splice.phi R θ + 2 * Real.pi * R
noncomputable def tailConstant (E : CollisionTail.Spatial) (K θ : ℝ) (x : ℕ) : ℝ :=
  contourLength K E.bounds.Rcircle θ / (E.bounds.L * 2 * Real.pi) *
    (1 + contourRadius (E.bounds.Rtwo / 4) K E.bounds.Rcircle / E.bounds.L) ^ x

theorem tailIntegral_bound (E : CollisionTail.Spatial) (m x : ℕ) (f : ℂ → ℂ)
    (u K θ δ A : ℝ) (W : ℂ → ℂ) (hK : 0 ≤ K) (hu : |u| ≤ E.bounds.Rtwo / 4)
    (hθ : 0 < θ) (hπ : θ < Real.pi) (hφ₁ : Splice.phi E.bounds.Rcircle θ ≤ 1)
    (hδ : 0 ≤ δ) (hδφ : δ ≤ Splice.phi E.bounds.Rcircle θ)
    (hχ : ∀ y ∈ Icc (-Splice.phi E.bounds.Rcircle θ) (Splice.phi E.bounds.Rcircle θ),
      |LocalDescent.correction f (u : ℂ) y| ≤ K * |y| ^ 2 ∧
      |LocalDescent.correctionSlope f (u : ℂ) y| ≤ K * |y|)
    (hW : ∀ z ∈ EndpointReduction.longTrace (Splice.curve f u E.bounds.Rcircle θ)
      (Splice.extent E.bounds.Rcircle θ) δ, ‖W z‖ ≤ Real.exp A) :
    ‖tailIntegral E.rate m f u E.bounds.Rcircle θ δ W (rho E.rate x)‖ ≤
      tailConstant E K θ x * Real.exp A := by
  let R := E.bounds.Rcircle
  let φ := Splice.phi R θ
  let RΓ := contourRadius (E.bounds.Rtwo / 4) K R
  let P := (1 + RΓ / E.bounds.L) ^ x
  have hR : 0 < R := E.bounds.Rcircle_pos
  have hL := E.bounds.L_pos
  have hRtwo := E.bounds.Rtwo_pos
  have hpi := Real.pi_pos
  have hφ : 0 < φ := Splice.phi_pos hR hθ hπ
  have hρ := splice_norm_le f u R θ (E.bounds.Rtwo / 4) K hR.le hu hK
    (by rwa [abs_of_pos hφ]) (hχ φ ⟨by linarith, le_rfl⟩).1 (fun y hy => (hχ y hy).1)
  have hP : 0 ≤ P := by dsimp [P, RΓ, contourRadius]; positivity
  have hblue (y : ℝ) (hy : y ∈ Icc (-φ) (-δ) ∪ Icc δ φ) :
      ‖blueIntegrand f u W (rho E.rate x) y‖ ≤ (1 + K) * (P * Real.exp A) := by
    have hyφ : y ∈ Icc (-φ) φ := by rcases hy with hy | hy <;> constructor <;> linarith [hy.1, hy.2]
    have hyδ : δ ≤ |y| := by
      rcases hy with hy | hy
      · exact le_trans (by linarith [hy.2]) (neg_le_abs y)
      · exact hy.1.trans (le_abs_self y)
    have hrho := rho_norm_le E.rate E.bounds.L RΓ E.bounds.L_pos (fun k => (E.rate_lower k).le) x _
      (hρ _ (Or.inl ⟨y, hyφ, rfl⟩))
    have hv := velocity_norm_le f u y K hK ((abs_le.mpr hyφ).trans hφ₁) (hχ y hyφ).2
    have hw := hW _ (Splice.blue_mem_complement f u R θ δ y hR hθ hπ hyδ (abs_le.mpr hyφ))
    dsimp [blueIntegrand]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (P * (1 + K)) * Real.exp A := mul_le_mul
        (mul_le_mul hrho hv (norm_nonneg _) hP) hw (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hred (a : ℝ) (ha : a ∈ Icc (θ - 2 * Real.pi) (-θ)) :
      ‖redIntegrand f u R θ W (rho E.rate x) a‖ ≤ R * (P * Real.exp A) := by
    have hrho := rho_norm_le E.rate E.bounds.L RΓ E.bounds.L_pos (fun k => (E.rate_lower k).le) x _
      (hρ _ (Or.inr ⟨a, ha, rfl⟩))
    have hw := hW _ (Splice.circle_mem_complement f u R θ δ a hR hθ hπ hδφ ha)
    dsimp [redIntegrand]
    rw [norm_mul, norm_mul, circleVelocity_norm, abs_of_pos hR]
    calc
      _ ≤ (P * R) * Real.exp A := mul_le_mul
        (mul_le_mul_of_nonneg_right hrho hR.le) hw (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have htail := complementaryIntegral_bound (blueIntegrand f u W (rho E.rate x))
    (redIntegrand f u R θ W (rho E.rate x)) φ θ δ (1 + K) R (P * Real.exp A)
    hδ hδφ hθ.le hπ.le (by positivity) hR.le (by positivity) hblue hred
  have hprefix : ‖1 / ((E.rate m : ℂ) * 2 * Real.pi * I)‖ ≤ (E.bounds.L * 2 * Real.pi)⁻¹ := by
    simp only [one_div, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (E.rate_pos m), norm_ofNat, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (E.rate_lower m).le (by norm_num)) Real.pi_pos.le
  rw [tailIntegral, norm_mul]
  have hh := mul_le_mul hprefix htail (norm_nonneg _) (by positivity : 0 ≤ (E.bounds.L * 2 * Real.pi)⁻¹)
  exact hh.trans_eq (by dsimp [tailConstant, contourLength, P, RΓ, R, φ]; ring)

end Saddle
