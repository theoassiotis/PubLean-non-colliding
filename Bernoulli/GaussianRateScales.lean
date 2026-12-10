module
public import Bernoulli.Proposition34

/-! Deterministic logarithmic scales for the quantitative Gaussian limit. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory
open scoped Topology NNReal
namespace CollisionTail.ScaleData

noncomputable def gaussianLogScale {T : Type} [Preorder T] (S : ScaleData T) (t : T) : ℝ :=
  1 + Real.log (S.gamma t)⁻¹

 theorem gaussianLogScale_tendsto {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    Tendsto S.gaussianLogScale atTop atTop := by
  have hγ : Tendsto S.gamma atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨S.gamma_tendsto_zero hm, S.gamma_pos_eventually hm⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hγ)
  exact tendsto_atTop_mono (fun t => by dsimp [gaussianLogScale]; linarith) hl

 theorem gaussianLogScale_upper {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, S.gaussianLogScale t ≤ 1 + (1 / 2 : ℝ) * Real.log (S.sigma t) := by
  filter_upwards [S.gamma_lower_eventually hm, S.gamma_pos_eventually hm,
    S.sigma_pos_eventually hm] with t hg hγ hσ
  have hi := (inv_le_inv₀ hγ (Real.rpow_pos_of_pos hσ _)).mpr hg
  have hl := Real.log_le_log (inv_pos.mpr hγ) hi
  rw [← Real.rpow_neg hσ.le, neg_neg, Real.log_rpow hσ] at hl
  dsimp [gaussianLogScale]
  linarith

 theorem gaussianLogScale_pos_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, 1 ≤ S.gaussianLogScale t := by
  filter_upwards [S.gamma_pos_eventually hm, S.gamma_lt_one_eventually hm] with t hγ hγ₁
  have hi : 1 ≤ (S.gamma t)⁻¹ := (one_le_inv₀ hγ).mpr hγ₁.le
  have hl := Real.log_nonneg hi
  dsimp [gaussianLogScale]
  linarith

/-- Every polynomial in the logarithmic error scale is absorbed by a positive
power of gamma. This supplies the last comparison in the source's Step 7. -/
 theorem gaussianLogScale_power_gamma {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun t => S.gaussianLogScale t ^ a * S.gamma t ^ b) atTop (𝓝 0) := by
  have hl := S.gaussianLogScale_tendsto hm
  have hex := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb).comp hl
  have hh := hex.mul_const (Real.exp b)
  simp only [zero_mul] at hh
  apply hh.congr'
  filter_upwards [S.gamma_pos_eventually hm] with t hγ
  have he : S.gamma t ^ b = Real.exp (-b * S.gaussianLogScale t) * Real.exp b := by
    rw [Real.rpow_def_of_pos hγ, ← Real.exp_add]
    congr 1
    dsimp [gaussianLogScale]
    rw [Real.log_inv]
    ring
  rw [he]
  dsimp only [Function.comp_apply]
  ring

end CollisionTail.ScaleData
