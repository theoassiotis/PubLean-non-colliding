module
public import Bernoulli.Proposition42Paper

/-! Removing the endpoint cutoff for bounded Lipschitz observables. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Set Filter Complex
open scoped Topology NNReal
namespace CollisionTail
namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

/-- Endpoint expectations equal expectations on any realization with the
    independent joint endpoint law. -/
theorem freeExpectation_eq_path_integral {N : ℕ}
    (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N)) (t : T) (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin N → ℕ)
    (hX : Measurable X) (hmap : μ.map X = M.productLaw t x) :
    (∫ y, F (V t y) ∂M.productLaw t x) = ∫ ω, F (V t (X ω)) ∂μ := by
  rw [← hmap, integral_map hX.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

theorem free_gaussian_limit_with [NoTopOrder T] {N : ℕ}
    (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (hV : ∀ᶠ t in atTop, ∀ y, (∀ i, M.scales.inWindow t (y i)) →
      V t y = stationaryVector M.scales M.family.phase t y)
    (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : T, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (V t y) ∂M.productLaw t x) - ∫ u, F u ∂standardGaussianMeasure N| ≤
        K * M.scales.psiG t := by
  let H := fun u => (F u : ℂ)
  obtain ⟨T₁, K₁, hK₁, h₁⟩ := M.proposition_3_5 x H
    (PolynomialGaussianTest.of_bounded_lipschitz F B L hF hL).gaussianTest
  obtain ⟨D, hD, hbad⟩ := M.productWindow_bad x
  have hrate : ∀ᶠ t in atTop, M.scales.gamma t ≤ M.scales.psiG t := by
    simpa using M.scales.log_exp_gamma_le_psi M.mean_tendsto 0 1 0 0
      (by norm_num) le_rfl (by norm_num)
  have hlate : ∀ᶠ t in atTop,
      |(∫ y, F (V t y) ∂M.productLaw t x) - ∫ u, F u ∂standardGaussianMeasure N| ≤
        (K₁ + B * D) * M.scales.psiG t := by
    filter_upwards [eventually_gt_atTop T₁, hbad, hrate, hV] with t ht hbad hrate hV
    let W := M.productWindow (N := N) t
    let μ := M.productLaw t x
    let f := fun y => H (V t y)
    have hi : Integrable f μ := (integrable_const B).mono'
      (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa [f, H] using hF (V t y))
    have he : (∫ y, windowObservable M.scales M.family.phase H t y ∂μ) = ∫ y in W, f y ∂μ := by
      rw [← integral_indicator (M.productWindow_measurable t)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      classical
      by_cases hy : y ∈ W
      · have hv := hV y hy
        change _ = W.indicator f y
        rw [Set.indicator_of_mem hy]
        have hy' : ∀ i, M.scales.inWindow t (y i) := hy
        simp only [windowObservable, ite_eq_left hy', f, hv]
      · have hy' : ¬∀ i, M.scales.inWindow t (y i) := hy
        change _ = W.indicator f y
        rw [Set.indicator_of_notMem hy]
        simp only [windowObservable, ite_eq_right hy']
    have herr : ‖(∫ y, f y ∂μ) - ∫ y, windowObservable M.scales M.family.phase H t y ∂μ‖ ≤
        B * D * M.scales.psiG t := by
      rw [he, ← integral_add_compl (M.productWindow_measurable t) hi, add_sub_cancel_left]
      apply (norm_integral_le_integral_norm _).trans
      have hin : IntegrableOn (fun y => ‖f y‖) Wᶜ μ := hi.norm.integrableOn
      have hib : IntegrableOn (fun _y : Fin N → ℕ => B) Wᶜ μ := integrable_const B
      have hb := integral_mono hin hib
        (fun y => (show ‖f y‖ ≤ B by simpa [f, H] using hF (V t y)))
      rw [setIntegral_const, smul_eq_mul] at hb
      have h₁ := mul_le_mul_of_nonneg_left hbad hB
      have h₂ := mul_le_mul_of_nonneg_left hrate (mul_nonneg hB hD.le)
      change _ ≤ _ at hb
      nlinarith only [hb, h₁, h₂]
    have hmain := (h₁ t ht).2.2.2
    change ‖(∫ y, windowObservable M.scales M.family.phase H t y ∂μ) - gaussianExpectation H‖ ≤ _ at hmain
    have hb := (norm_sub_le_norm_sub_add_norm_sub (∫ y, f y ∂μ)
      (∫ y, windowObservable M.scales M.family.phase H t y ∂μ) (gaussianExpectation H)).trans
      (add_le_add herr hmain)
    rw [← integral_standardGaussianMeasure N H] at hb
    simp only [f, H, integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hb
    exact hb.trans_eq (by ring)
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp hlate
  exact ⟨T₀, K₁ + B * D, by positivity, fun t ht => h₀ t ht.le⟩

end GaussianModel
end CollisionTail
