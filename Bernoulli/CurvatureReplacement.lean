module
public import Bernoulli.DecouplingEstimate

/-! Quantitative replacement of the exact saddle curvature by Sigma squared,
including the gamma lower bound from Definition 1.12. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology
namespace CollisionTail

theorem ScaleData.sigma_inv_le_sqrt_gamma_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, (S.sigma t)⁻¹ ≤ Real.sqrt (S.gamma t) := by
  have hs : Tendsto (fun t => (S.sigma t) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (S.sigma_tendsto hm)
  obtain ⟨T₀, hT⟩ := eventually_atTop.mp (hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [eventually_ge_atTop T₀, (S.sigma_tendsto hm).eventually (eventually_ge_atTop 1)] with t ht hσ
  have hb : BddAbove ((fun s => (S.sigma s) ^ (-(1 / 2 : ℝ))) '' Ici t) :=
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (hT s (ht.trans hs)).le⟩
  have hself := le_csSup hb (show (S.sigma t) ^ (-(1 / 2 : ℝ)) ∈
    ((fun s => (S.sigma s) ^ (-(1 / 2 : ℝ))) '' Ici t) from ⟨t, le_rfl, rfl⟩)
  have hg : (S.sigma t) ^ (-(1 / 2 : ℝ)) ≤ S.gamma t := hself.trans (le_max_right _ _)
  have hp : 0 < S.sigma t := zero_lt_one.trans_le hσ
  apply (Real.le_sqrt (inv_nonneg.mpr hp.le) ((Real.rpow_nonneg hp.le _).trans hg)).mpr
  calc
    (S.sigma t)⁻¹ ^ 2 = (S.sigma t) ^ (-2 : ℝ) := by rw [Real.rpow_neg hp.le, Real.rpow_two, inv_pow]
    _ ≤ (S.sigma t) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hσ (by norm_num)
    _ ≤ _ := hg

def CurvatureReplacementProperties {T : Type} [Preorder T] (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
    |saddleCurvature (phase t m) - S.sigma t ^ 2| ≤ A * Real.sqrt (S.gamma t) * S.sigma t ^ 2

theorem curvatureReplacement {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ}
    (P : PhaseProperties S phase) (V : StationaryProperties S phase)
    (A : SaddleProperties S phase) (hm : Tendsto S.mean atTop atTop) :
    CurvatureReplacementProperties S phase := by
  obtain ⟨_, _, _, _, Cw, _, _, _, _, hCw, _, _, _, hcompare⟩ := P.uniform_estimates
  obtain ⟨r, CA, _, _, _, hv⟩ := V
  obtain ⟨K, Q, rr, _, _, _, _, ha⟩ := A
  let B := 2 * (2 * (S.spatial.bounds.L⁻¹ * (2 * S.upperConstant) + 2) * S.gap⁻¹ + 3 * S.cesaro.Λ)
  have hB : 0 < B := by
    have hL := S.spatial.bounds.L_pos
    have hU := S.upperConstant_pos
    have hgap := S.gap_pos
    have hΛ := S.cesaro.Λ_pos
    dsimp [B]; positivity
  refine ⟨Cw * (1 + B), by positivity, ?_⟩
  filter_upwards [hcompare, hv, ha, S.newton_bound_eventually hm,
    S.sigma_inv_le_sqrt_gamma_eventually hm, (S.sigma_tendsto hm).eventually (eventually_ge_atTop 1)]
    with t hc hv ha hn hγ hσ m hmwin
  obtain ⟨u, U⟩ := hv m hmwin
  have C := ha m hmwin
  have hueq : saddle (phase t m) = u := by rw [saddle, U.selected, Complex.ofReal_re]
  have hσinv : (S.sigma t)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hσ
  have hσinv0 : 0 ≤ (S.sigma t)⁻¹ := inv_nonneg.mpr (by linarith)
  have hu : |saddle (phase t m)| ≤ B * Real.sqrt (S.gamma t) := by
    have hnu := U.newton_size.trans (mul_le_mul_of_nonneg_left (hn m hmwin) (by norm_num))
    have hi : (S.sigma t)⁻¹ ^ 2 ≤ Real.sqrt (S.gamma t) := by nlinarith
    rw [hueq]
    dsimp [ScaleData.newtonError, B] at *
    nlinarith [mul_le_mul_of_nonneg_left hi S.cesaro.Λ_pos.le]
  have huR : (saddle (phase t m) : ℂ) ∈ ball 0 S.spatial.bounds.Rtwo := by
    rw [mem_ball_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    linarith [C.small, S.spatial.bounds.Rtwo_pos]
  have hh := (Complex.abs_re_le_norm _).trans (hc m hmwin _ huR)
  rw [C.curvature_real] at hh
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs] at hh
  apply hh.trans
  have hm := mul_le_mul_of_nonneg_left hu hCw.le
  nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (S.sigma t))]

theorem Spatial.curvatureReplacement (E : Spatial) (C : Cesaro E.rate) :
    CurvatureReplacementProperties (E.scales C) E.phase :=
  CollisionTail.curvatureReplacement (E.proposition_2_3 C) (E.proposition_2_4 C) (E.saddleProperties C) (E.mean_tendsto C)

theorem Discrete.curvatureReplacement (E : Discrete) (C : Cesaro E.rate) :
    CurvatureReplacementProperties (E.scales C) E.phase :=
  CollisionTail.curvatureReplacement (E.proposition_2_3 C) (E.proposition_2_4 C) (E.saddleProperties C) E.meanSum_tendsto

end CollisionTail
