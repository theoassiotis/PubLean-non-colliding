module
public import Bernoulli.GaussianCutoffRemoval

/-! Proposition 3.5, equations (189)--(190), for arbitrary particle number
and the full polynomial-growth locally Lipschitz test-function class. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail
namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

 theorem proposition_3_5 {N : ℕ} (x : Fin N → ℕ)
    (H : EuclideanSpace ℝ (Fin N) → ℂ) (hH : GaussianTest H) :
    QuantitativeGaussianLimit M.toCharacteristicModel x H := by
  let p := 12 * (hH.q + 1)
  have hp : 2 ≤ p := by dsimp [p]; linarith [hH.q_nonneg]
  have hqp : hH.q ≤ p := by dsimp [p]; linarith [hH.q_nonneg]
  obtain ⟨CW, hCW, hWmom⟩ := M.window_moment x p hp
  obtain ⟨CB, hCB, hBad⟩ := M.productWindow_bad x
  obtain ⟨CM, hCM, hMain⟩ := M.cutoff_comparison x H hH
  let D := hH.C * (1 + (2 : ℝ) ^ hH.q)
  have hD : 0 < D := by dsimp [D]; have := hH.C_pos; positivity
  let GP := ∫ v : EuclideanSpace ℝ (Fin N), ‖v‖ ^ p ∂standardGaussianMeasure N
  have hGP : 0 ≤ GP := integral_nonneg fun v => Real.rpow_nonneg (norm_nonneg v) p
  have hiGP := standardGaussian_norm_moment N p (by linarith)
  let C := CM + 2 * hH.C * (CW + GP) + D * CB + 1
  have hC : 0 < C := by dsimp [C]; have := hH.C_pos; positivity
  have hRate : ∀ᶠ t in atTop,
      M.scales.gaussianLogScale t ^ (1 / 12 : ℝ) * M.scales.gamma t ≤ M.scales.psiG t := by
    have hh := M.scales.log_exp_gamma_le_psi M.mean_tendsto (1 / 12) 1 0 0 (by norm_num) le_rfl (by norm_num)
    simpa only [zero_mul, Real.exp_zero, mul_one, Real.rpow_one] using hh
  have hFinal : ∀ᶠ t in atTop,
      0 < M.scales.gamma t ∧ M.scales.gamma t < 1 ∧
      Integrable (windowObservable M.scales M.family.phase H t) (M.productLaw t x) ∧
      ‖(∫ y, windowObservable M.scales M.family.phase H t y ∂M.productLaw t x) - gaussianExpectation H‖ ≤ C * M.scales.psiG t := by
    filter_upwards [hWmom, hBad, hMain, hRate, M.scales.gaussianLogScale_pos_eventually M.mean_tendsto,
      M.scales.gamma_pos_eventually M.mean_tendsto, M.scales.gamma_lt_one_eventually M.mean_tendsto]
      with t hWmom hBad hMain hRate hL hγ hγ₁
    let L := M.scales.gaussianLogScale t
    let A := gaussianCutoffRadius L hH.q
    let f := cutoffObservable H A
    let B := hH.C * (1 + (2 * A) ^ hH.q)
    have hLp : 0 < L := by dsimp [L]; linarith
    have hA : 1 ≤ A := gaussianCutoffRadius_one_le L hH.q hL hH.q_nonneg
    have hAp : 0 < A := by linarith
    have hB : 0 ≤ B := by dsimp [B]; have := hH.C_pos; positivity
    have hψ : 0 ≤ M.scales.psiG t := Real.rpow_nonneg hLp.le _
    have hTail : A ^ (hH.q - p) ≤ M.scales.psiG t := (gaussianCutoffRadius_growth L hH.q hL hH.q_nonneg).2.2
    have hBc : B ≤ D * L ^ (1 / 12 : ℝ) := hH.cutoff_scale_bound L hL
    have hiHW := hH.integrable_of_moment (M.windowVectorLaw t x) p hqp hWmom.1
    have hiWindow := (M.windowVectorLaw_integrable_iff t x H hH.continuous.measurable).mp hiHW
    refine ⟨hγ, hγ₁, hiWindow, ?_⟩
    rw [M.windowVectorLaw_integral t x H hH.continuous.measurable, ← integral_standardGaussianMeasure N H]
    have hWerr : ‖(∫ v, H v ∂M.windowVectorLaw t x) - ∫ v, f v ∂M.windowVectorLaw t x‖ ≤
        (2 * hH.C * CW) * M.scales.psiG t := by
      have hh := hH.cutoff_integral_error (M.windowVectorLaw t x) A p hA hqp hWmom.1
      apply hh.trans
      have h₁ := mul_le_mul_of_nonneg_left hWmom.2 (show 0 ≤ 2 * hH.C * A ^ (hH.q - p) by have := hH.C_pos; positivity)
      have h₂ := mul_le_mul_of_nonneg_left hTail (show 0 ≤ 2 * hH.C * CW by have := hH.C_pos; positivity)
      nlinarith only [h₁, h₂]
    have hGerr : ‖(∫ v, f v ∂standardGaussianMeasure N) - ∫ v, H v ∂standardGaussianMeasure N‖ ≤
        (2 * hH.C * GP) * M.scales.psiG t := by
      have hh := hH.cutoff_integral_error (standardGaussianMeasure N) A p hA hqp hiGP
      rw [norm_sub_rev] at hh
      apply hh.trans
      have h₂ := mul_le_mul_of_nonneg_left hTail (show 0 ≤ 2 * hH.C * GP by have := hH.C_pos; positivity)
      convert h₂ using 1; ring
    have hcf : Continuous f := hH.continuous.mul (Complex.continuous_ofReal.comp (physicalCutoff_continuous A))
    have hfb (v : EuclideanSpace ℝ (Fin N)) : ‖f v‖ ≤ B := hH.cutoff_norm_bound A hA v
    have hBerr : ‖(∫ v, f v ∂M.windowVectorLaw t x) - ∫ v, f v ∂M.vectorLaw t x‖ ≤
        (D * CB) * M.scales.psiG t := by
      have hh := M.cutoff_complement_bound t x f hcf.measurable B hfb
      rw [norm_sub_rev] at hh
      apply hh.trans
      have h₁ := mul_le_mul_of_nonneg_left hBad hB
      have h₂ := mul_le_mul_of_nonneg_right hBc (show 0 ≤ CB * M.scales.gamma t by positivity)
      have h₃ := mul_le_mul_of_nonneg_left hRate (show 0 ≤ D * CB by positivity)
      nlinarith only [h₁, h₂, h₃]
    have hMerr : ‖(∫ v, f v ∂M.vectorLaw t x) - ∫ v, f v ∂standardGaussianMeasure N‖ ≤
        CM * M.scales.psiG t := hMain
    have hh := norm_chain_four
      (∫ v, H v ∂M.windowVectorLaw t x) (∫ v, f v ∂M.windowVectorLaw t x)
      (∫ v, f v ∂M.vectorLaw t x) (∫ v, f v ∂standardGaussianMeasure N)
      (∫ v, H v ∂standardGaussianMeasure N)
    have hsum := add_le_add (add_le_add (add_le_add hWerr hBerr) hMerr) hGerr
    apply hh.trans (hsum.trans _)
    dsimp [C]
    nlinarith only [hψ]
  obtain ⟨T₀, hT⟩ := eventually_atTop.mp hFinal
  exact ⟨T₀, C, hC, fun t ht => hT t (le_of_lt ht)⟩

end GaussianModel

/-- Proposition 3.5, (189)--(190), continuous time under (A1) and (A2). -/
 theorem Spatial.proposition_3_5 (E : Spatial) (C : Cesaro E.rate) (N : ℕ) (x : Fin N → ℕ)
    (H : EuclideanSpace ℝ (Fin N) → ℂ) (hH : GaussianTest H) :
    QuantitativeGaussianLimit (E.characteristicModel C) x H :=
  (E.gaussianModel C).proposition_3_5 x H hH

/-- Proposition 3.5, (189)--(190), arbitrary mixed schedules under (A1)/(A2). -/
 theorem Discrete.proposition_3_5 (E : Discrete) (C : Cesaro E.rate) (N : ℕ) (x : Fin N → ℕ)
    (H : EuclideanSpace ℝ (Fin N) → ℂ) (hH : GaussianTest H) :
    QuantitativeGaussianLimit (E.characteristicModel C) x H :=
  (E.gaussianModel C).proposition_3_5 x H hH

end CollisionTail
