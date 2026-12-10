module
public import Bernoulli.Proposition310

/-! The quantitative asymptotic is unchanged by any bounded-observable
choice of stationary coordinates outside the endpoint window. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Complex Set Filter
open scoped Topology NNReal
namespace CollisionTail.KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] [NoMaxOrder T] (M : KarlinMcGregorModel T)

noncomputable def killedObservableWith {N : ℕ} (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (t : T) (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ) (y : Fin N → ℕ) : ℂ :=
  (M.killedDensity t x y : ℂ) * (F (V t y) : ℂ)

noncomputable def killedExpectationWith {N : ℕ} (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (t : T) (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ) : ℂ :=
  ∫ y, M.killedObservableWith V t x F y ∂M.toGaussianModel.productLaw t x

omit [NoMaxOrder T] in
theorem killedObservableWith_bound {N : ℕ} (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (t : T) (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ)
    (hF : ∀ u, ‖F u‖ ≤ B) (y : Fin N → ℕ) : ‖M.killedObservableWith V t x F y‖ ≤ B := by
  have hd := M.killedDensity_bounds t x y
  rw [killedObservableWith, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.1,
    Complex.norm_real]
  exact (mul_le_mul hd.2 (hF _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)

omit [NoMaxOrder T] in
theorem killedObservableWith_integrable {N : ℕ} (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (t : T) (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ)
    (hF : ∀ u, ‖F u‖ ≤ B) : Integrable (M.killedObservableWith V t x F) (M.toGaussianModel.productLaw t x) :=
  (integrable_const B).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall (M.killedObservableWith_bound V t x F B hF))

omit [NoMaxOrder T] in
theorem killedExpectationWith_eq_sum {N : ℕ} (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (t : T) (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ)
    (hF : ∀ u, ‖F u‖ ≤ B) :
    M.killedExpectationWith V t x F = ∑' y : Fin N → ℕ, (M.killed t x y : ℂ) * (F (V t y) : ℂ) := by
  unfold killedExpectationWith
  rw [integral_countable (M.killedObservableWith_integrable V t x F B hF)]
  apply tsum_congr
  intro y
  rw [killedObservableWith, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, M.killedDensity_mass]

omit [NoMaxOrder T] in
theorem killed_extension_error {N : ℕ} (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (hV : ∀ᶠ t in atTop, ∀ y, (∀ i, M.scales.inWindow t (y i)) →
      V t y = stationaryVector M.scales M.family.phase t y)
    (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      ‖M.killedExpectationWith V t x F - M.killedExpectation t x F‖ ≤
        C * M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N := by
  obtain ⟨D, c, hD, hc, ht⟩ := M.toGaussianModel.productWindow_exponential x
  refine ⟨2 * B * D + 1, by positivity, ?_⟩
  filter_upwards [ht, hV, M.scales.exp_le_psi_power M.mean_tendsto 1 c (by norm_num) hc (collisionDegree N)]
    with t ht hV he
  simp only [Real.rpow_one] at he
  let W := M.toGaussianModel.productWindow (N := N) t
  let μ := M.toGaussianModel.productLaw t x
  let f := M.killedObservableWith V t x F
  let g := M.killedObservable t x F
  have hif : Integrable f μ := M.killedObservableWith_integrable V t x F B hF
  have hig : Integrable g μ := M.killedObservable_integrable t x F B hB hF
  have hi : Integrable (fun y => f y - g y) μ := hif.sub hig
  have hb (y : Fin N → ℕ) : ‖f y - g y‖ ≤ 2 * B := by
    apply (norm_sub_le _ _).trans
    have h₁ : ‖f y‖ ≤ B := M.killedObservableWith_bound V t x F B hF y
    have h₂ : ‖g y‖ ≤ B := M.killedObservable_bound t x F B hB hF y
    linarith
  have hzero : (∫ y in W, f y - g y ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (M.toGaussianModel.productWindow_measurable t)] with y hy
    change (M.killedDensity t x y : ℂ) * (F (V t y) : ℂ) -
      (M.killedDensity t x y : ℂ) * (F (stationaryVector M.scales M.family.phase t y) : ℂ) = 0
    rw [hV y hy, sub_self]
  have hid : M.killedExpectationWith V t x F - M.killedExpectation t x F = ∫ y in Wᶜ, f y - g y ∂μ := by
    change (∫ y, f y ∂μ) - ∫ y, g y ∂μ = _
    rw [← integral_sub hif hig, ← integral_add_compl (M.toGaussianModel.productWindow_measurable t) hi,
      hzero, zero_add]
  rw [hid]
  apply (norm_integral_le_integral_norm _).trans
  have hin : IntegrableOn (fun y => ‖f y - g y‖) Wᶜ μ := hi.norm.integrableOn
  have hib : IntegrableOn (fun _y : Fin N → ℕ => 2 * B) Wᶜ μ := integrable_const _
  have hh := integral_mono hin hib hb
  rw [setIntegral_const, smul_eq_mul] at hh
  apply hh.trans
  have h₁ := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * B)
  have h₂ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * B * D)
  have hn := (Real.exp_pos (-c * M.scales.sigma t)).le.trans he
  nlinarith only [h₁, h₂, hn]

theorem proposition_3_10_with {N : ℕ} (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (hV : ∀ᶠ t in atTop, ∀ y, (∀ i, M.scales.inWindow t (y i)) →
      V t y = stationaryVector M.scales M.family.phase t y)
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : T, ∃ C : ℝ, 0 < C ∧ ∀ t > T₀,
      0 < M.scales.sigma t ∧ 0 < M.leadingScale t x ∧
      ‖M.killedExpectationWith V t x F / (M.leadingScale t x : ℂ) - gaussianChamberExpectation F‖ ≤
        C * M.scales.psiG t := by
  have hh : 0 < h M.scales.spatial.rate x := h_pos _ M.scales.spatial.rate_pos x hx
  obtain ⟨T₀, CK, hCK, hK⟩ := M.proposition_3_10 x hx F B L hB hF hL
  obtain ⟨CE, hCE, hE⟩ := M.killed_extension_error V hV x F B hB hF
  obtain ⟨T₁, ht⟩ := eventually_atTop.mp hE
  let C := CE / h M.scales.spatial.rate x + CK
  refine ⟨T₀ ⊔ T₁, C, by dsimp [C]; positivity, ?_⟩
  intro t hT
  have hT₀ := lt_of_le_of_lt le_sup_left hT
  have hT₁ := (lt_of_le_of_lt le_sup_right hT).le
  obtain ⟨hσ, hs, hb⟩ := hK t hT₀
  have hsC : (M.leadingScale t x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have ha : (M.scales.sigma t)⁻¹ ^ collisionDegree N ≠ 0 := pow_ne_zero _ (inv_ne_zero hσ.ne')
  have hd : ‖(M.killedExpectationWith V t x F - M.killedExpectation t x F) /
      (M.leadingScale t x : ℂ)‖ ≤ CE / h M.scales.spatial.rate x * M.scales.psiG t := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    apply (div_le_div_of_nonneg_right (ht t hT₁) hs.le).trans_eq
    unfold leadingScale
    field_simp
  refine ⟨hσ, hs, ?_⟩
  have hid : M.killedExpectationWith V t x F / (M.leadingScale t x : ℂ) - gaussianChamberExpectation F =
      (M.killedExpectationWith V t x F - M.killedExpectation t x F) / (M.leadingScale t x : ℂ) +
        (M.killedExpectation t x F / (M.leadingScale t x : ℂ) - gaussianChamberExpectation F) := by ring
  rw [hid]
  apply (norm_add_le _ _).trans
  dsimp [C]
  nlinarith only [hd, hb]

end CollisionTail.KarlinMcGregorModel
