module
public import Bernoulli.GaussianCutoffSmoothing

/-! The quantitative Gaussian limit for the time-dependent bounded cutoff.
The exponential density estimate avoids any auxiliary volume truncation. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail.GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

 theorem cutoff_comparison {N : ℕ} (x : Fin N → ℕ)
    (H : EuclideanSpace ℝ (Fin N) → ℂ) (hH : GaussianTest H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      let A := gaussianCutoffRadius (M.scales.gaussianLogScale t) hH.q
      ‖(∫ v, cutoffObservable H A v ∂M.vectorLaw t x) -
          ∫ v, cutoffObservable H A v ∂standardGaussianMeasure N‖ ≤ C * M.scales.psiG t := by
  let D := hH.C * (1 + (2 : ℝ) ^ hH.q)
  have hD : 0 < D := by dsimp [D]; have := hH.C_pos; positivity
  let G₁ := ∫ z : EuclideanSpace ℝ (Fin N), ‖z‖ ∂standardGaussianMeasure N
  let G₂ := ∫ z : EuclideanSpace ℝ (Fin N), Real.exp (‖z‖ ^ 2 / 4) ∂standardGaussianMeasure N
  have hG₁ : 0 ≤ G₁ := integral_nonneg fun _ => norm_nonneg _
  have hG₂ : 0 ≤ G₂ := integral_nonneg fun _ => (Real.exp_pos _).le
  let a := (N : ℝ) / 3 + 1 / 12
  refine ⟨16 * D * G₁ + D * N + 2 * D * G₂ + 1, by positivity, ?_⟩
  filter_upwards [M.vectorLaw_charFun_growing x, M.scales.gaussianLogScale_pos_eventually M.mean_tendsto,
    M.scales.gamma_pos_eventually M.mean_tendsto,
    M.scales.log_exp_gamma_le_psi M.mean_tendsto a (1 / 4) 2 (1 / 6) (by norm_num) (by norm_num) (by norm_num),
    M.scales.log_exp_decay_le_psi M.mean_tendsto a (1 / 6) 2 (by norm_num) (by norm_num)]
    with t hcf hL hγ hcfRate htailRate
  let L := M.scales.gaussianLogScale t
  let A := gaussianCutoffRadius L hH.q
  let ε := gaussianWidth L
  let R := M.scales.gaussianFrequency t
  let B := hH.C * (1 + (2 * A) ^ hH.q)
  let θ := L ^ (1 / 6 : ℝ)
  let j := L ^ a
  have hLp : 0 < L := by dsimp [L]; linarith
  have hA : 1 ≤ A := gaussianCutoffRadius_one_le L hH.q hL hH.q_nonneg
  have hε : 0 < ε := gaussianWidth_pos L hLp
  have hR : 0 < R := Real.rpow_pos_of_pos hLp _
  have hB : 0 ≤ B := by dsimp [B]; have := hH.C_pos; positivity
  have hψ : 0 ≤ M.scales.psiG t := Real.rpow_nonneg hLp.le _
  have hBj : B ≤ D * L ^ (1 / 12 : ℝ) := hH.cutoff_scale_bound L hL
  have hAj : A ^ 2 ≤ θ := (gaussianCutoffRadius_growth L hH.q hL hH.q_nonneg).2.1
  have hJac : (ε ^ N)⁻¹ ≤ L ^ ((N : ℝ) / 3) := gaussianWidth_jacobian N L hLp
  have hWidth : (ε * R) ^ 2 / 4 = 4 * θ := gaussianWidth_frequency L hLp
  have hraw := hH.cutoff_smoothing_bound A ε R ((N : ℝ) * M.scales.gamma t ^ (1 / 4 : ℝ)) hA hε hR
    (by positivity) (M.vectorLaw t x) (standardGaussianMeasure N) (fun u hu => hcf u hu)
  dsimp only at hraw
  have hPow : L ^ (1 / 12 : ℝ) * L ^ (-(1 / 3 : ℝ)) = M.scales.psiG t := by
    rw [← Real.rpow_add hLp]
    norm_num
    rfl
  have hPhysical : 4 * B * ε * G₁ ≤ 16 * D * G₁ * M.scales.psiG t := by
    have hh := mul_le_mul_of_nonneg_right hBj (show 0 ≤ 4 * ε * G₁ by positivity)
    have he : 4 * (D * L ^ (1 / 12 : ℝ)) * ε * G₁ = 16 * D * G₁ * M.scales.psiG t := by
      dsimp [ε, gaussianWidth]
      rw [show 4 * (D * L ^ (1 / 12 : ℝ)) * (4 * L ^ (-(1 / 3 : ℝ))) * G₁ =
        16 * D * G₁ * (L ^ (1 / 12 : ℝ) * L ^ (-(1 / 3 : ℝ))) by ring, hPow]
    nlinarith only [hh, he]
  have hPref : B * (ε ^ N)⁻¹ ≤ D * j := by
    have hh := mul_le_mul hBj hJac (inv_nonneg.mpr (pow_nonneg hε.le N)) (by positivity)
    apply hh.trans_eq
    dsimp [j, a]
    rw [Real.rpow_add hLp]
    ring
  have hExp : Real.exp (2 * A ^ 2) ≤ Real.exp (2 * θ) := Real.exp_le_exp.mpr (by linarith)
  have hPrefExp := mul_le_mul hPref hExp (Real.exp_pos _).le (by dsimp [j]; positivity)
  have hCF : B * Real.exp (2 * A ^ 2) * (ε ^ N)⁻¹ * ((N : ℝ) * M.scales.gamma t ^ (1 / 4 : ℝ)) ≤
      D * N * M.scales.psiG t := by
    have h₁ := mul_le_mul_of_nonneg_right hPrefExp (show 0 ≤ (N : ℝ) * M.scales.gamma t ^ (1 / 4 : ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hcfRate (show 0 ≤ D * N by positivity)
    dsimp only [θ, j, L] at h₁ ⊢
    nlinarith only [h₁, h₂]
  have hTailExp : Real.exp (2 * A ^ 2) * Real.exp (-(4 * θ)) ≤ Real.exp (-2 * θ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hTail : B * Real.exp (2 * A ^ 2) * (ε ^ N)⁻¹ * (2 * Real.exp (-(ε * R) ^ 2 / 4) * G₂) ≤
      2 * D * G₂ * M.scales.psiG t := by
    have he : -(ε * R) ^ 2 / 4 = -(4 * θ) := by linarith [hWidth]
    rw [he]
    have h₁ := mul_le_mul hPref hTailExp (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by dsimp [j]; positivity)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2 * G₂ by positivity)
    have h₃ := mul_le_mul_of_nonneg_left htailRate (show 0 ≤ 2 * D * G₂ by positivity)
    dsimp only [θ, j, L] at h₂ ⊢
    nlinarith only [h₂, h₃]
  change ‖(∫ v, cutoffObservable H A v ∂M.vectorLaw t x) - ∫ v, cutoffObservable H A v ∂standardGaussianMeasure N‖ ≤ _
  have heq : 4 * B * ε * G₁ + B * Real.exp (2 * A ^ 2) * (ε ^ N)⁻¹ *
      ((N : ℝ) * M.scales.gamma t ^ (1 / 4 : ℝ) + 2 * Real.exp (-(ε * R) ^ 2 / 4) * G₂) =
      (4 * B * ε * G₁) + (B * Real.exp (2 * A ^ 2) * (ε ^ N)⁻¹ * ((N : ℝ) * M.scales.gamma t ^ (1 / 4 : ℝ))) +
      (B * Real.exp (2 * A ^ 2) * (ε ^ N)⁻¹ * (2 * Real.exp (-(ε * R) ^ 2 / 4) * G₂)) := by ring
  change _ ≤ 4 * B * ε * G₁ + B * Real.exp (2 * A ^ 2) * (ε ^ N)⁻¹ *
    ((N : ℝ) * M.scales.gamma t ^ (1 / 4 : ℝ) + 2 * Real.exp (-(ε * R) ^ 2 / 4) * G₂) at hraw
  rw [heq] at hraw
  have hh := hraw.trans (add_le_add (add_le_add hPhysical hCF) hTail)
  exact hh.trans (by nlinarith only [hψ])

end CollisionTail.GaussianModel
