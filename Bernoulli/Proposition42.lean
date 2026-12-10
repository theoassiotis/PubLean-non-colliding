module
public import Bernoulli.ConditionedEndpointLaw
public import Bernoulli.GOELaw
public import Bernoulli.ConditionalRatioEstimate

/-! Proposition 4.2: the quantitative survival-conditioned GOE limit.
Both numerator and denominator refer to actual independently killed path laws. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Set Filter
open scoped Topology NNReal
namespace CollisionTail
namespace KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] [NoMaxOrder T] (M : KarlinMcGregorModel T)

theorem proposition_4_2_with {N : ℕ}
    (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (hV : ∀ᶠ t in atTop, ∀ y, (∀ i, M.scales.inWindow t (y i)) →
      V t y = stationaryVector M.scales M.family.phase t y)
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : T, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < M.killedMass t x ∧
      |M.conditionedExpectationReal V t x F - goeExpectation F| ≤ K * M.scales.psiG t := by
  obtain ⟨T₁, K₁, hK₁, h₁⟩ := M.proposition_3_10_real_with V hV x hx F B L hB hF hL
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
      |M.conditionedExpectationReal V t x F - goeExpectation F| ≤ K * M.scales.psiG t := by
    filter_upwards [eventually_gt_atTop T₁, eventually_gt_atTop T₀, hlow] with t ht₁ ht₀ hlow
    obtain ⟨hσ, hnum⟩ := h₁ t ht₁
    have hden := (h₀ t ht₀).2
    rw [gaussianCollisionConstant_eq_collisionConstant] at hden
    let d := h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ))
    have hd : 0 < d := by dsimp [d]; positivity
    have hm : 0 < M.killedMass t x := by
      have hs := (le_div_iff₀ hd).mp hlow.le
      exact (mul_pos (half_pos hc) hd).trans_le hs
    have hr : (M.killedExpectationReal V t x F / d) / (M.killedMass t x / d) =
        M.killedExpectationReal V t x F / M.killedMass t x := by field_simp
    refine ⟨hm, ?_⟩
    rw [M.conditionedExpectationReal_eq_ratio, goeExpectation, ← hr]
    exact conditional_ratio_error_rate _ _ _ _ K₁ K₀ (M.scales.psiG t) hc hlow.le hnum hden
  obtain ⟨T₂, h₂⟩ := eventually_atTop.mp hlate
  exact ⟨T₂, K, hK, fun t ht => h₂ t ht.le⟩

end KarlinMcGregorModel

theorem Spatial.proposition_4_2 (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < PureBirth.survivalProbability E.toPureBirth t x ∧
      |(E.karlinMcGregorModel C).conditionedExpectationReal (E.paperStationaryVector C) t x F -
        goeExpectation F| ≤ K * (E.scales C).psiG t := by
  simpa only [E.killedMass_eq_survival C, E.karlinMcGregorModel_scales C] using
    (E.karlinMcGregorModel C).proposition_4_2_with (E.paperStationaryVector C)
      (E.paperStationaryVector_agrees C) x hx F B L hB hF hL

theorem Discrete.proposition_4_2 (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < Mixed.survivalProbability E.toMixed 0 t x ∧
      |(E.karlinMcGregorModel C).conditionedExpectationReal (E.paperStationaryVector C) t x F -
        goeExpectation F| ≤ K * (E.scales C).psiG t := by
  simpa only [E.killedMass_eq_survival C, E.karlinMcGregorModel_scales C] using
    (E.karlinMcGregorModel C).proposition_4_2_with (E.paperStationaryVector C)
      (E.paperStationaryVector_agrees C) x hx F B L hB hF hL

end CollisionTail
