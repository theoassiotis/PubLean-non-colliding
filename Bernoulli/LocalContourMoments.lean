module
public import Bernoulli.PrefactorTaylor
public import Bernoulli.LocalGaussianIntegral
public import Bernoulli.SaddleProperties

/-! The actual local contour integrals (110)--(112), including their exact
normalization and finite Taylor identity. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set MeasureTheory Inhomogeneous
namespace Saddle

theorem velocity_continuous (f : ℂ → ℂ) (u : ℝ) : Continuous (LocalDescent.velocity f u) := by
  have h := (LocalDescent.curve_contDiff f u).continuous_deriv (by simp)
  have he : deriv (LocalDescent.curve f u) = LocalDescent.velocity f u :=
    funext (fun x => (LocalDescent.curve_hasDerivAt f u x).deriv)
  rwa [he] at h

noncomputable def localIntegral (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u δ : ℝ) (p : ℂ → ℂ) : ℂ :=
  1 / ((rate m : ℂ) * 2 * Real.pi * I) *
    ∫ x in -δ..δ, p (LocalDescent.curve f u x) * LocalDescent.velocity f u x *
      Complex.exp (f (LocalDescent.curve f u x))

noncomputable def localMoment (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u δ : ℝ) (n : ℕ) : ℂ := localIntegral rate m f u δ (fun z => (z - (u : ℂ)) ^ n)

noncomputable def eta (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u δ : ℝ) (P₀ : ℂ) (n : ℕ) : ℂ := localMoment rate m f u δ n / P₀

theorem localMoment_factor (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u δ : ℝ) (n : ℕ) :
    localMoment rate m f u δ n =
      (Complex.exp (f (u : ℂ)) / ((rate m : ℂ) * 2 * Real.pi * I)) *
        normalizedMoment f u δ n := by
  unfold localMoment localIntegral normalizedMoment
  have he (x : ℝ) : Complex.exp (f (LocalDescent.curve f u x)) =
      Complex.exp (f (u : ℂ)) * Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ)) := by
    rw [← Complex.exp_add, add_sub_cancel]
  simp_rw [he]
  have hi : (fun x => (LocalDescent.curve f u x - (u : ℂ)) ^ n * LocalDescent.velocity f u x *
      (Complex.exp (f (u : ℂ)) * Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ)))) =
      fun x => Complex.exp (f (u : ℂ)) * ((LocalDescent.curve f u x - (u : ℂ)) ^ n *
        LocalDescent.velocity f u x * Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ))) := by
    funext x; ring
  rw [hi, intervalIntegral.integral_const_mul]
  ring

theorem local_taylor (rate : ℕ → ℝ) (m x : ℕ) (f : ℂ → ℂ) (u δ : ℝ)
    (hc : ContinuousOn (fun x => f (LocalDescent.curve f u x)) (uIcc (-δ) δ)) :
    localIntegral rate m f u δ (rho rate x) =
      ∑ n ∈ Finset.range (x + 1), iteratedDeriv n (rho rate x) (u : ℂ) / (n.factorial : ℂ) *
        localMoment rate m f u δ n := by
  have hcont (n : ℕ) : ContinuousOn (fun y => (LocalDescent.curve f u y - (u : ℂ)) ^ n *
      LocalDescent.velocity f u y * Complex.exp (f (LocalDescent.curve f u y))) (uIcc (-δ) δ) :=
    ((((LocalDescent.curve_contDiff f u).continuous.sub continuous_const).pow n).continuousOn.mul
      (velocity_continuous f u).continuousOn).mul (Complex.continuous_exp.comp_continuousOn hc)
  unfold localIntegral localMoment
  simp_rw [rho_taylor rate x (u : ℂ), Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [localIntegral, Finset.mul_sum, mul_assoc, intervalIntegral.integral_const_mul]
    apply Finset.sum_congr rfl
    intro n _
    ring
  · intro n _
    have hh := ((hcont n).intervalIntegrable (μ := volume)).const_mul
      (iteratedDeriv n (rho rate x) (u : ℂ) / (n.factorial : ℂ))
    simpa only [mul_assoc] using hh

theorem local_eta_expansion (rate : ℕ → ℝ) (m x : ℕ) (f : ℂ → ℂ) (u δ : ℝ)
    (P₀ : ℂ) (hP : P₀ ≠ 0)
    (hc : ContinuousOn (fun x => f (LocalDescent.curve f u x)) (uIcc (-δ) δ)) :
    localIntegral rate m f u δ (rho rate x) =
      (∑ n ∈ Finset.range (x + 1), iteratedDeriv n (rho rate x) (u : ℂ) / (n.factorial : ℂ) *
        eta rate m f u δ P₀ n) * P₀ := by
  rw [local_taylor rate m x f u δ hc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  simp only [eta, mul_assoc, div_mul_cancel₀ _ hP]

end Saddle
namespace CollisionTail

theorem SaddleCertificate.phase_continuousOn {T : Type} {S : ScaleData T}
    {phase : T → ℕ → ℂ → ℂ} {t : T} {m : ℕ} {K Q r δ : ℝ}
    (C : SaddleCertificate S phase t m K Q r) (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (hf : DifferentiableOn ℂ (phase t m) (ball 0 S.spatial.bounds.Rtwo)) :
    ContinuousOn (fun x => phase t m (LocalDescent.curve (phase t m) (saddle (phase t m)) x))
      (uIcc (-δ) δ) := by
  rw [uIcc_of_le (by linarith : -δ ≤ δ)]
  apply hf.continuousOn.comp (LocalDescent.curve_contDiff _ _).continuous.continuousOn
  intro x hx
  exact C.image_small x ((abs_le.mpr hx).trans hδr)

end CollisionTail
