module
public import Bernoulli.KilledWindowTransfer

/-! Integrating the polynomial kernel remainder gives the endpoint-window
version of (253), without any convergence premise for killed particles. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Complex Set Filter
open scoped Topology NNReal
namespace CollisionTail.KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] [NoMaxOrder T] (M : KarlinMcGregorModel T)

theorem gaussian_leading_limit {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      IntegrableOn (M.leadingObservable t F) (M.toGaussianModel.productWindow t)
        (M.toGaussianModel.productLaw t (fun _ : Fin N => 0)) ∧
      ‖(∫ y in M.toGaussianModel.productWindow t, M.leadingObservable t F y
          ∂M.toGaussianModel.productLaw t (fun _ : Fin N => 0)) - gaussianChamberExpectation F‖ ≤
        C * M.scales.psiG t := by
  classical
  obtain ⟨T₀, C, hC, ht⟩ := M.toGaussianModel.proposition_3_5 (fun _ : Fin N => 0)
    (fun u => chamberVandermonde u * (F u : ℂ)) (chamberVandermonde_gaussianTest F B L hF hL)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop T₀] with t hT
  have hh := ht t hT
  have hid : (M.toGaussianModel.productWindow t).indicator (M.leadingObservable t F) =
      windowObservable M.scales M.family.phase (fun u => chamberVandermonde u * (F u : ℂ)) t := by
    funext y
    simp only [GaussianModel.productWindow, Set.indicator, leadingObservable, windowObservable]
    rfl
  have hi : Integrable ((M.toGaussianModel.productWindow t).indicator (M.leadingObservable t F))
      (M.toGaussianModel.productLaw t (fun _ : Fin N => 0)) := by
    rw [hid]
    exact hh.2.2.1
  refine ⟨(integrable_indicator_iff (M.toGaussianModel.productWindow_measurable t)).mp hi, ?_⟩
  rw [← integral_indicator (M.toGaussianModel.productWindow_measurable t), hid]
  rw [← gaussianExpectation_chamber]
  exact hh.2.2.2

theorem window_expectation_comparison {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (L : ℝ≥0)
    (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      ‖(∫ y in M.toGaussianModel.productWindow t, M.killedObservable t x F y
          ∂M.toGaussianModel.productLaw t x) -
        (M.leadingScale t x : ℂ) *
          (∫ y in M.toGaussianModel.productWindow t, M.leadingObservable t F y
            ∂M.toGaussianModel.productLaw t (fun _ : Fin N => 0))‖ ≤
        C * M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N := by
  obtain ⟨C₁, p, hC₁, hpoint⟩ := M.window_pointwise_comparison x F B hB hF
  obtain ⟨C₂, hC₂, hmom⟩ := M.toGaussianModel.window_polynomial_moment (fun _ : Fin N => 0) p
  obtain ⟨_, _, hlead⟩ := M.gaussian_leading_limit F B L hF hL
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hpoint, hmom, hlead, M.base_probability_positive,
    M.scales.psiG_le_one M.mean_tendsto] with t hpoint hmom hlead hbase hψ
  let W := M.toGaussianModel.productWindow (N := N) t
  let μ := M.toGaussianModel.productLaw t (fun _ : Fin N => 0)
  let K := C₁ * M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N
  let D (y : Fin N → ℕ) := M.orderedRatioObservable t x F y -
    (M.leadingScale t x : ℂ) * M.leadingObservable t F y
  have hK : 0 ≤ K := by
    have hs : 0 ≤ M.scales.sigma t := Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg hC₁.le hψ.1.le) (pow_nonneg (inv_nonneg.mpr hs) _)
  have hDom : IntegrableOn (fun y => K * (1 + ‖stationaryVector M.scales M.family.phase t y‖) ^ p) W μ :=
    hmom.1.const_mul K
  have hiD : IntegrableOn D W μ := hDom.mono' (measurable_of_countable _).aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem (M.toGaussianModel.productWindow_measurable t)] with y hy
    exact hpoint y hy)
  have hiLead : IntegrableOn (fun y => (M.leadingScale t x : ℂ) * M.leadingObservable t F y) W μ :=
    hlead.1.const_mul _
  have hiRatio : IntegrableOn (M.orderedRatioObservable t x F) W μ := by
    apply (hiD.add hiLead).congr
    filter_upwards with y
    change D y + (M.leadingScale t x : ℂ) * M.leadingObservable t F y = M.orderedRatioObservable t x F y
    exact sub_add_cancel _ _
  rw [M.window_change_initial t x hx F hbase hiRatio
    (M.killedObservable_integrable t x F B hB hF).integrableOn]
  rw [← integral_const_mul, ← integral_sub hiRatio hiLead]
  have hb := (norm_integral_le_integral_norm D).trans
    (integral_mono_ae hiD.norm hDom (by
      filter_upwards [ae_restrict_mem (M.toGaussianModel.productWindow_measurable t)] with y hy
      exact hpoint y hy))
  apply hb.trans
  rw [integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left hmom.2 hK
  dsimp [K] at hh
  nlinarith only [hh]

end CollisionTail.KarlinMcGregorModel
