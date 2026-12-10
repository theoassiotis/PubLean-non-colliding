module
public import Bernoulli.ReciprocalCoordinates

/-! Polynomial control of the determinant ratio transfers the reciprocal
coordinate comparison to the independently killed law at its natural scale. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Inhomogeneous Complex Set Filter
open scoped Topology NNReal
namespace CollisionTail.KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : KarlinMcGregorModel T)

theorem orderedRatio_polynomial_bound {N : ℕ} (x : Fin N → ℕ) :
    ∃ K : ℝ, ∃ p : ℕ, 0 < K ∧ ∀ᶠ t in atTop, ∀ y : Fin N → ℕ,
      (∀ i, M.scales.inWindow t (y i)) →
      ‖M.orderedRatioObservable t x (fun _ => 1) y‖ ≤
        K * (M.scales.sigma t)⁻¹ ^ collisionDegree N *
          (1 + ‖stationaryVector M.scales M.family.phase t y‖) ^ p := by
  obtain ⟨C, p, hC, ht⟩ := M.window_pointwise_comparison x (fun _ => 1) 1 zero_le_one (by simp)
  let Q := chamberVandermonde_polynomial_test N
  let d := ∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, 1
  let K := C + |h M.scales.spatial.rate x| * Q.C + 1
  refine ⟨K, max p d, by dsimp [K]; have := Q.positive; positivity, ?_⟩
  filter_upwards [ht, M.scales.psiG_le_one M.mean_tendsto] with t ht hψ y hy
  let R := 1 + ‖stationaryVector M.scales M.family.phase t y‖
  let a := (M.scales.sigma t)⁻¹ ^ collisionDegree N
  have hR : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg (stationaryVector M.scales M.family.phase t y)]
  have ha : 0 ≤ a := pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  have hlead : ‖M.leadingObservable t (fun _ => 1) y‖ ≤ Q.C * R ^ d := by
    simpa only [leadingObservable, Complex.ofReal_one, mul_one] using
      Q.bound R hR _ (by dsimp [R]; linarith [norm_nonneg (stationaryVector M.scales M.family.phase t y)])
  have hs : ‖(M.leadingScale t x : ℂ)‖ = |h M.scales.spatial.rate x| * a := by
    rw [Complex.norm_real, Real.norm_eq_abs, leadingScale, abs_mul]
    change |h M.scales.spatial.rate x| * |a| = _
    rw [abs_of_nonneg ha]
  have hh := norm_add_le
    (M.orderedRatioObservable t x (fun _ => 1) y - (M.leadingScale t x : ℂ) * M.leadingObservable t (fun _ => 1) y)
    ((M.leadingScale t x : ℂ) * M.leadingObservable t (fun _ => 1) y)
  rw [sub_add_cancel, norm_mul, hs] at hh
  have h₁ := mul_le_mul_of_nonneg_right hψ.2 (show 0 ≤ C * a * R ^ p by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hlead (mul_nonneg (abs_nonneg (h M.scales.spatial.rate x)) ha)
  have hp := pow_le_pow_right₀ hR (le_max_left p d)
  have hd := pow_le_pow_right₀ hR (le_max_right p d)
  have h₃ := mul_le_mul_of_nonneg_left hp (mul_nonneg hC.le ha)
  have h₄ := mul_le_mul_of_nonneg_left hd (show 0 ≤ |h M.scales.spatial.rate x| * a * Q.C by have := Q.positive; positivity)
  have h₀ := ht y hy
  change _ ≤ C * M.scales.psiG t * a * R ^ p at h₀
  change _ ≤ K * a * R ^ max p d
  dsimp [K]
  nlinarith only [hh, h₀, h₁, h₂, h₃, h₄, mul_nonneg ha (pow_nonneg (by linarith : 0 ≤ R) (max p d))]

theorem window_change_initial_mul {N : ℕ} (t : T) (x : Fin N → ℕ) (hx : StrictMono x)
    (f : (Fin N → ℕ) → ℂ)
    (hbase : ∀ m, M.scales.inWindow t m → 0 < M.decoupling.probability t 0 m)
    (hi₀ : IntegrableOn (fun y => M.orderedRatioObservable t x (fun _ => 1) y * f y)
      (M.toGaussianModel.productWindow t) (M.toGaussianModel.productLaw t (fun _ => 0)))
    (hi : IntegrableOn (fun y => M.killedObservable t x (fun _ => 1) y * f y)
      (M.toGaussianModel.productWindow t) (M.toGaussianModel.productLaw t x)) :
    (∫ y in M.toGaussianModel.productWindow t, M.killedObservable t x (fun _ => 1) y * f y
      ∂M.toGaussianModel.productLaw t x) =
      ∫ y in M.toGaussianModel.productWindow t, M.orderedRatioObservable t x (fun _ => 1) y * f y
        ∂M.toGaussianModel.productLaw t (fun _ => 0) := by
  rw [setIntegral_countable _ (Set.to_countable _) hi, setIntegral_countable _ (Set.to_countable _) hi₀]
  apply tsum_congr
  intro y
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← mul_assoc]
  rw [M.orderedRatio_atom_identity t x y.val hx (fun _ => 1) (fun i => hbase _ (y.property i))]

/-- The coordinate substitution error retains the small killed scale.
    Boundedness controls the complement, while the determinant ratio and
    weighted coordinate moment control the endpoint window. -/
theorem reciprocal_killed_error {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (L : ℝ≥0)
    (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      ‖M.killedExpectationWith (reciprocalVector M.scales) t x F - M.killedExpectation t x F‖ ≤
        C * M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N := by
  obtain ⟨K, p, hK, hratio⟩ := M.orderedRatio_polynomial_bound x
  obtain ⟨CE, hCE, herr⟩ := M.toGaussianModel.reciprocal_error_weighted_moment (fun _ : Fin N => 0) p
  obtain ⟨D, c, hD, hc, htail⟩ := M.toGaussianModel.productWindow_exponential x
  let C := K * L * CE + 2 * B * D + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hratio, herr, htail, M.base_probability_positive,
    M.scales.sqrt_gamma_le_psi M.mean_tendsto,
    M.scales.exp_le_psi_power M.mean_tendsto 1 c (by norm_num) hc (collisionDegree N)]
    with t hratio herr htail hbase hε he
  simp only [Real.rpow_one] at he
  let W := M.toGaussianModel.productWindow (N := N) t
  let μ := M.toGaussianModel.productLaw t x
  let μ₀ := M.toGaussianModel.productLaw t (fun _ : Fin N => 0)
  let a := (M.scales.sigma t)⁻¹ ^ collisionDegree N
  let P := fun y : Fin N → ℕ => (1 + ‖stationaryVector M.scales M.family.phase t y‖) ^ p
  let e := fun y : Fin N → ℕ => ‖reciprocalVector M.scales t y - stationaryVector M.scales M.family.phase t y‖
  let f := fun y => (F (reciprocalVector M.scales t y) : ℂ) - (F (stationaryVector M.scales M.family.phase t y) : ℂ)
  let g := fun y => M.killedObservableWith (reciprocalVector M.scales) t x F y - M.killedObservable t x F y
  have ha : 0 ≤ a := pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  have hif := M.killedObservableWith_integrable (reciprocalVector M.scales) t x F B hF
  have hig := M.killedObservable_integrable t x F B hB hF
  have hi : Integrable g μ := hif.sub hig
  have hg (y) : g y = M.killedObservable t x (fun _ => 1) y * f y := by
    simp only [g, f, killedObservableWith, killedObservable, Complex.ofReal_one, mul_one]
    ring
  have hfb (y) : ‖f y‖ ≤ (L : ℝ) * e y := by
    simpa only [f, e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      dist_eq_norm] using hL.dist_le_mul (reciprocalVector M.scales t y) (stationaryVector M.scales M.family.phase t y)
  have hpoint (y) (hy : y ∈ W) :
      ‖M.orderedRatioObservable t x (fun _ => 1) y * f y‖ ≤ (K * a * L) * (P y * e y) := by
    rw [norm_mul]
    have hh := mul_le_mul (hratio y hy) (hfb y) (norm_nonneg _) (by dsimp [P]; positivity : 0 ≤ K * a * P y)
    convert! hh using 1
    ring
  have hiDom : IntegrableOn (fun y => (K * a * L) * (P y * e y)) W μ₀ := herr.1.const_mul _
  have hi₀ : IntegrableOn (fun y => M.orderedRatioObservable t x (fun _ => 1) y * f y) W μ₀ := by
    apply hiDom.mono' (measurable_of_countable _).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (M.toGaussianModel.productWindow_measurable t)] with y hy
    exact hpoint y hy
  have hiMul : IntegrableOn (fun y => M.killedObservable t x (fun _ => 1) y * f y) W μ := by
    simpa only [← hg] using hi.integrableOn (s := W)
  have hw : ‖∫ y in W, g y ∂μ‖ ≤ (K * L * CE) * M.scales.psiG t * a := by
    simp_rw [hg]
    rw [M.window_change_initial_mul t x hx f hbase hi₀ hiMul]
    apply (norm_integral_le_integral_norm _).trans
    have hb := integral_mono_ae hi₀.norm hiDom (by
      filter_upwards [ae_restrict_mem (M.toGaussianModel.productWindow_measurable t)] with y hy
      exact hpoint y hy)
    rw [integral_const_mul] at hb
    have hb' := mul_le_mul_of_nonneg_left herr.2 (show 0 ≤ K * a * L by positivity)
    have hb'' := mul_le_mul_of_nonneg_left hε (show 0 ≤ K * a * L * CE by positivity)
    nlinarith only [hb, hb', hb'']
  have hgb (y) : ‖g y‖ ≤ 2 * B := by
    exact (norm_sub_le _ _).trans (by
      have h₁ := M.killedObservableWith_bound (reciprocalVector M.scales) t x F B hF y
      have h₂ := M.killedObservable_bound t x F B hB hF y
      change _ ≤ _ at h₁ h₂
      linarith)
  have htail' : ‖∫ y in Wᶜ, g y ∂μ‖ ≤ (2 * B * D) * M.scales.psiG t * a := by
    apply (norm_integral_le_integral_norm _).trans
    have hiN : IntegrableOn (fun y => ‖g y‖) Wᶜ μ := hi.norm.integrableOn
    have hiB : IntegrableOn (fun _y : Fin N → ℕ => 2 * B) Wᶜ μ := integrable_const _
    have hb := integral_mono hiN hiB hgb
    rw [setIntegral_const, smul_eq_mul] at hb
    have h₁ := mul_le_mul_of_nonneg_left htail (show 0 ≤ 2 * B by positivity)
    have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * B * D by positivity)
    nlinarith only [hb, h₁, h₂]
  change ‖(∫ y, M.killedObservableWith (reciprocalVector M.scales) t x F y ∂μ) -
    ∫ y, M.killedObservable t x F y ∂μ‖ ≤ _
  rw [← integral_sub hif hig, ← integral_add_compl (M.toGaussianModel.productWindow_measurable t) hi]
  apply (norm_add_le _ _).trans
  have hn : 0 ≤ M.scales.psiG t * a := mul_nonneg ((Real.sqrt_nonneg _).trans hε) ha
  dsimp [C]
  nlinarith only [hw, htail', hn]

end CollisionTail.KarlinMcGregorModel
