module
public import Bernoulli.CoordinateKernelTransfer

/-! Quantitative Gaussian, killed, and conditional GOE limits for the
reciprocal-rate coordinates. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Inhomogeneous Complex Set Filter
open scoped Topology NNReal
namespace CollisionTail
namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] [NoTopOrder T] (M : GaussianModel T)

theorem reciprocal_free_limit {N : ℕ} (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (L : ℝ≥0)
    (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : T, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (reciprocalVector M.scales t y) ∂M.productLaw t x) -
        ∫ u, F u ∂standardGaussianMeasure N| ≤ K * M.scales.psiG t := by
  obtain ⟨T₁, K₁, hK₁, h₁⟩ := M.free_gaussian_limit_with
    (stationaryVector M.scales M.family.phase) (Eventually.of_forall fun _ _ _ => rfl) x F B L hB hF hL
  obtain ⟨CE, hCE, herr⟩ := M.reciprocal_error_weighted_moment x 0
  simp only [pow_zero, one_mul] at herr
  obtain ⟨D, hD, htail⟩ := M.productWindow_bad x
  have hrate : ∀ᶠ t in atTop, M.scales.gamma t ≤ M.scales.psiG t := by
    simpa using M.scales.log_exp_gamma_le_psi M.mean_tendsto 0 1 0 0
      (by norm_num) le_rfl (by norm_num)
  let K := K₁ + L * CE + 2 * B * D + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hlate : ∀ᶠ t in atTop,
      |(∫ y, F (reciprocalVector M.scales t y) ∂M.productLaw t x) -
        ∫ u, F u ∂standardGaussianMeasure N| ≤ K * M.scales.psiG t := by
    filter_upwards [eventually_gt_atTop T₁, herr, htail, hrate,
      M.scales.sqrt_gamma_le_psi M.mean_tendsto] with t ht herr htail hrate hε
    let μ := M.productLaw t x
    let W := M.productWindow (N := N) t
    let f := fun y => F (reciprocalVector M.scales t y)
    let g := fun y => F (stationaryVector M.scales M.family.phase t y)
    have hif : Integrable f μ := (integrable_const B).mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun y => hF _)
    have hig : Integrable g μ := (integrable_const B).mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun y => hF _)
    have hi : Integrable (fun y => f y - g y) μ := hif.sub hig
    have hw : ‖∫ y in W, f y - g y ∂μ‖ ≤ (L : ℝ) * CE * M.scales.psiG t := by
      apply (norm_integral_le_integral_norm _).trans
      have hiDom := herr.1.const_mul (L : ℝ)
      have hb := integral_mono hi.norm.integrableOn hiDom (fun y => by
        simpa only [← dist_eq_norm] using hL.dist_le_mul
          (reciprocalVector M.scales t y) (stationaryVector M.scales M.family.phase t y))
      rw [integral_const_mul] at hb
      have hb' := mul_le_mul_of_nonneg_left herr.2 L.coe_nonneg
      have hb'' := mul_le_mul_of_nonneg_left hε (mul_nonneg L.coe_nonneg hCE.le)
      nlinarith only [hb, hb', hb'']
    have hgb (y) : ‖f y - g y‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith [hF (reciprocalVector M.scales t y), hF (stationaryVector M.scales M.family.phase t y)])
    have hc : ‖∫ y in Wᶜ, f y - g y ∂μ‖ ≤ (2 * B * D) * M.scales.psiG t := by
      apply (norm_integral_le_integral_norm _).trans
      have hin : IntegrableOn (fun y => ‖f y - g y‖) Wᶜ μ := hi.norm.integrableOn
      have hib : IntegrableOn (fun _y : Fin N → ℕ => 2 * B) Wᶜ μ := integrable_const _
      have hb := integral_mono hin hib hgb
      rw [setIntegral_const, smul_eq_mul] at hb
      have hb' := mul_le_mul_of_nonneg_left htail (show 0 ≤ 2 * B by positivity)
      have hb'' := mul_le_mul_of_nonneg_left hrate (show 0 ≤ 2 * B * D by positivity)
      nlinarith only [hb, hb', hb'']
    have he : ‖(∫ y, f y ∂μ) - ∫ y, g y ∂μ‖ ≤
        (L * CE + 2 * B * D) * M.scales.psiG t := by
      rw [← integral_sub hif hig, ← integral_add_compl (M.productWindow_measurable t) hi]
      exact (norm_add_le _ _).trans (by nlinarith only [hw, hc])
    have hb := (norm_sub_le_norm_sub_add_norm_sub (∫ y, f y ∂μ) (∫ y, g y ∂μ)
      (∫ u, F u ∂standardGaussianMeasure N)).trans (add_le_add he (h₁ t ht))
    have hψ : 0 ≤ M.scales.psiG t := (Real.sqrt_nonneg _).trans hε
    dsimp [K]
    simpa only [Real.norm_eq_abs] using hb.trans (by nlinarith only [hψ])
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp hlate
  exact ⟨T₀, K, hK, fun t ht => h₀ t ht.le⟩

end GaussianModel
namespace KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] [NoMaxOrder T] (M : KarlinMcGregorModel T)

/-- The normalized coordinate numerator, equation (272). -/
theorem reciprocal_killed_limit {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (L : ℝ≥0)
    (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : T, ∃ C : ℝ, 0 < C ∧ ∀ t > T₀,
      0 < M.scales.sigma t ∧
      |M.killedExpectationReal (reciprocalVector M.scales) t x F /
          (h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ))) -
        gaussianChamberExpectationReal F| ≤ C * M.scales.psiG t := by
  obtain ⟨T₁, CK, hCK, hK⟩ := M.proposition_3_10 x hx F B L hB hF hL
  obtain ⟨CE, hCE, hE⟩ := M.reciprocal_killed_error x hx F B L hB hF hL
  obtain ⟨T₂, h₂⟩ := eventually_atTop.mp hE
  have hh := h_pos M.scales.spatial.rate M.scales.spatial.rate_pos x hx
  let C := CK + CE / h M.scales.spatial.rate x
  refine ⟨T₁ ⊔ T₂, C, by dsimp [C]; positivity, ?_⟩
  intro t ht
  obtain ⟨hσ, hs, hb⟩ := hK t (lt_of_le_of_lt le_sup_left ht)
  have he := h₂ t (le_sup_right.trans ht.le)
  let a := (M.scales.sigma t)⁻¹ ^ collisionDegree N
  have ha : 0 < a := pow_pos (inv_pos.mpr hσ) _
  have hd : ‖(M.killedExpectationWith (reciprocalVector M.scales) t x F - M.killedExpectation t x F) /
      (M.leadingScale t x : ℂ)‖ ≤ CE / h M.scales.spatial.rate x * M.scales.psiG t := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    apply (div_le_div_of_nonneg_right he hs.le).trans_eq
    change CE * M.scales.psiG t * a / (h M.scales.spatial.rate x * a) = _
    field_simp
  have hid : M.killedExpectationWith (reciprocalVector M.scales) t x F / (M.leadingScale t x : ℂ) - gaussianChamberExpectation F =
      (M.killedExpectationWith (reciprocalVector M.scales) t x F - M.killedExpectation t x F) / (M.leadingScale t x : ℂ) +
      (M.killedExpectation t x F / (M.leadingScale t x : ℂ) - gaussianChamberExpectation F) := by ring
  have hb' : ‖M.killedExpectationWith (reciprocalVector M.scales) t x F / (M.leadingScale t x : ℂ) - gaussianChamberExpectation F‖ ≤ C * M.scales.psiG t := by
    rw [hid]
    exact (norm_add_le _ _).trans (by dsimp [C]; nlinarith only [hd, hb])
  rw [M.killedExpectationWith_ofReal, gaussianChamberExpectation_ofReal,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    M.leadingScale_eq_rpow t x hσ] at hb'
  exact ⟨hσ, hb'⟩

theorem reciprocal_conditioned_limit {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (L : ℝ≥0)
    (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : T, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < M.killedMass t x ∧
      |M.conditionedExpectationReal (reciprocalVector M.scales) t x F - goeExpectation F| ≤ K * M.scales.psiG t := by
  obtain ⟨T₁, K₁, hK₁, h₁⟩ := M.reciprocal_killed_limit x hx F B L hB hF hL
  obtain ⟨T₀, K₀, hK₀, h₀⟩ := M.killedMass_normalized_error x hx
  have hc : 0 < collisionConstant N := collisionConstant_pos N
  have hlow := (M.killedMass_normalized_tendsto x hx).eventually
    (lt_mem_nhds (by rw [gaussianCollisionConstant_eq_collisionConstant]; linarith :
      collisionConstant N / 2 < gaussianCollisionConstant N))
  let K := 2 * K₁ / collisionConstant N +
    2 * |gaussianChamberExpectationReal F| * K₀ / collisionConstant N ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hh := h_pos M.scales.spatial.rate M.scales.spatial.rate_pos x hx
  have hlate : ∀ᶠ t in atTop, 0 < M.killedMass t x ∧
      |M.conditionedExpectationReal (reciprocalVector M.scales) t x F - goeExpectation F| ≤ K * M.scales.psiG t := by
    filter_upwards [eventually_gt_atTop T₁, eventually_gt_atTop T₀, hlow] with t ht₁ ht₀ hlow
    obtain ⟨hσ, hnum⟩ := h₁ t ht₁
    have hden := (h₀ t ht₀).2
    rw [gaussianCollisionConstant_eq_collisionConstant] at hden
    let d := h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ))
    have hd : 0 < d := by dsimp [d]; positivity
    have hm : 0 < M.killedMass t x := by
      have hs := (le_div_iff₀ hd).mp hlow.le
      exact (mul_pos (half_pos hc) hd).trans_le hs
    have hr : (M.killedExpectationReal (reciprocalVector M.scales) t x F / d) / (M.killedMass t x / d) =
        M.killedExpectationReal (reciprocalVector M.scales) t x F / M.killedMass t x := by field_simp
    refine ⟨hm, ?_⟩
    rw [M.conditionedExpectationReal_eq_ratio, goeExpectation, ← hr]
    exact conditional_ratio_error_rate _ _ _ _ K₁ K₀ (M.scales.psiG t) hc hlow.le hnum hden
  obtain ⟨T₂, h₂⟩ := eventually_atTop.mp hlate
  exact ⟨T₂, K, hK, fun t ht => h₂ t ht.le⟩

end KarlinMcGregorModel
end CollisionTail
