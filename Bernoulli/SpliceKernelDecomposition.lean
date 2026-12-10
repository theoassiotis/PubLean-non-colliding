module
public import Bernoulli.ContourDecomposition
public import Bernoulli.ContourSizeBounds
public import Bernoulli.GeneralContours

/-! Equation (110) inside the actual contour representation of the kernel.
The complementary integral uses the branch-free weight. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set MeasureTheory Inhomogeneous
namespace Saddle

noncomputable def blueIntegrand (f : ℂ → ℂ) (u : ℝ) (W p : ℂ → ℂ) (x : ℝ) : ℂ :=
  p (LocalDescent.curve f u x) * LocalDescent.velocity f u x * W (LocalDescent.curve f u x)
noncomputable def redIntegrand (f : ℂ → ℂ) (u R θ : ℝ) (W p : ℂ → ℂ) (a : ℝ) : ℂ :=
  p (Descent.circle (Splice.center f u R θ) R a) * Splice.circleVelocity (Splice.center f u R θ) R a *
    W (Descent.circle (Splice.center f u R θ) R a)
noncomputable def tailIntegral (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u R θ δ : ℝ) (W p : ℂ → ℂ) : ℂ :=
  1 / ((rate m : ℂ) * 2 * Real.pi * I) *
    complementaryIntegral (blueIntegrand f u W p) (redIntegrand f u R θ W p) (Splice.phi R θ) θ δ

theorem spliced_integral (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ) (u R θ : ℝ)
    (W p : ℂ → ℂ) (hφ : Splice.phi R θ ≠ 0) :
    -1 / ((rate m : ℂ) * 2 * Real.pi * I) *
      (Splice.closedCurve f u R θ hφ).integral (fun z => p z * W z) =
      1 / ((rate m : ℂ) * 2 * Real.pi * I) *
        ((∫ x in -Splice.phi R θ..Splice.phi R θ, blueIntegrand f u W p x) +
          (∫ a in θ - 2 * Real.pi..-θ, redIntegrand f u R θ W p a)) := by
  rw [Splice.closedCurve_integral, intervalIntegral.integral_symm (Splice.phi R θ),
    intervalIntegral.integral_symm (-θ)]
  have hB : (fun x => LocalDescent.velocity f u x * (p (LocalDescent.curve f u x) * W (LocalDescent.curve f u x))) =
      blueIntegrand f u W p := by funext x; dsimp [blueIntegrand]; ring
  have hC : (fun a => Splice.circleVelocity (Splice.center f u R θ) R a *
      (p (Descent.circle (Splice.center f u R θ) R a) * W (Descent.circle (Splice.center f u R θ) R a))) =
      redIntegrand f u R θ W p := by funext a; dsimp [redIntegrand]; ring
  rw [hB, hC]
  ring

theorem spliced_decomposition (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ) (u R θ δ : ℝ)
    (W p : ℂ → ℂ) (hφ : Splice.phi R θ ≠ 0) (hδ : 0 ≤ δ) (hδφ : δ ≤ Splice.phi R θ)
    (hB : IntervalIntegrable (blueIntegrand f u W p) volume (-Splice.phi R θ) (Splice.phi R θ))
    (hexp : ∀ x ∈ Icc (-δ) δ, W (LocalDescent.curve f u x) = Complex.exp (f (LocalDescent.curve f u x))) :
    -1 / ((rate m : ℂ) * 2 * Real.pi * I) *
      (Splice.closedCurve f u R θ hφ).integral (fun z => p z * W z) =
      localIntegral rate m f u δ p + tailIntegral rate m f u R θ δ W p := by
  rw [spliced_integral, split_integral _ _ _ _ _ hδ hδφ hB, mul_add]
  dsimp [tailIntegral, localIntegral]
  congr 1
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hi : x ∈ Icc (-δ) δ := by
    rw [uIcc_of_le (by linarith)] at hx
    exact hx
  dsimp [blueIntegrand]
  rw [hexp x hi]

theorem normalized_expansion (rate : ℕ → ℝ) (m x : ℕ) (f : ℂ → ℂ) (u δ : ℝ)
    (P₀ P E : ℂ) (hP : P₀ ≠ 0)
    (hc : ContinuousOn (fun y => f (LocalDescent.curve f u y)) (uIcc (-δ) δ))
    (hfull : P = localIntegral rate m f u δ (rho rate x) + E) :
    P / P₀ - ∑ n ∈ Finset.range (x + 1), iteratedDeriv n (rho rate x) (u : ℂ) /
      (n.factorial : ℂ) * eta rate m f u δ P₀ n = E / P₀ := by
  rw [local_eta_expansion rate m x f u δ P₀ hP hc] at hfull
  rw [hfull, add_div, mul_div_cancel_right₀ _ hP, add_sub_cancel_left]

end Saddle
