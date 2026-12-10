module

public import Bernoulli.AsymptoticEnvironment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Definitions 1.11--1.12 and the deterministic scale bounds needed for
Theorem 1.13. Common estimates are shared by the two time regimes. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology NNReal

namespace CollisionTail

noncomputable def Spatial.secondSum (E : Spatial) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((E.rate k)⁻¹) ^ 2

theorem Spatial.reciprocal_bounds (E : Spatial) (n : ℕ) :
    E.bounds.B₁⁻¹ ≤ (E.rate n)⁻¹ ∧ (E.rate n)⁻¹ ≤ E.bounds.L⁻¹ := by
  have hL := E.bounds.L_pos
  have hr := E.rate_pos n
  constructor <;> gcongr
  · exact (E.rate_upper n).le
  · exact (E.rate_lower n).le

theorem Spatial.secondSum_bounds (E : Spatial) (n : ℕ) :
    E.bounds.B₁⁻¹ * ((n + 1 : ℕ) : ℝ) * reciprocalAverage E.rate n ≤ E.secondSum n ∧
      E.secondSum n ≤ ((n + 1 : ℕ) : ℝ) * (E.bounds.L⁻¹) ^ 2 := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  constructor
  · have h : E.bounds.B₁⁻¹ * (∑ k ∈ Finset.range (n + 1), (E.rate k)⁻¹) ≤ E.secondSum n := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have hk := (E.reciprocal_bounds k).1
      nlinarith [inv_pos.mpr (E.rate_pos k)]
    unfold reciprocalAverage
    convert h using 1
    field_simp
  · calc
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (E.bounds.L⁻¹) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        exact pow_le_pow_left₀ (inv_nonneg.mpr (E.rate_pos k).le) (E.reciprocal_bounds k).2 2
      _ = _ := by simp

/-- `mean` and `correction` are exactly the temporal sums in Definition 1.11.
The inequalities are proved for each concrete regime below. -/
structure ScaleData (T : Type) where
  spatial : Spatial
  cesaro : Cesaro spatial.rate
  mean : T → ℝ
  correction : T → ℝ
  mean_nonneg : ∀ t, 0 ≤ mean t
  correction_lower : ∀ t, -spatial.bounds.U * mean t ≤ correction t
  correction_upper : ∀ t, correction t ≤ mean t / spatial.bounds.B₂

namespace ScaleData

noncomputable def centreReal {T : Type} (S : ScaleData T) (t : T) : ℝ := S.mean t / S.cesaro.Λ

/-- Nearest integer, with half-integers rounded upward. -/
noncomputable def centre {T : Type} (S : ScaleData T) (t : T) : ℕ :=
  ⌊S.centreReal t + (1 / 2 : ℝ)⌋₊

noncomputable def variance {T : Type} (S : ScaleData T) (t : T) : ℝ :=
  S.spatial.secondSum (S.centre t) - S.correction t

noncomputable def sigma {T : Type} (S : ScaleData T) (t : T) : ℝ := Real.sqrt (S.variance t)

theorem centre_rounding {T : Type} (S : ScaleData T) (t : T) :
    |(S.centre t : ℝ) - S.centreReal t| ≤ 1 / 2 := by
  have hz : 0 ≤ S.centreReal t := div_nonneg (S.mean_nonneg t) S.cesaro.Λ_pos.le
  have hlo := Nat.floor_le (show 0 ≤ S.centreReal t + (1 / 2 : ℝ) by linarith)
  have hhi := Nat.lt_floor_add_one (S.centreReal t + (1 / 2 : ℝ))
  change |(⌊S.centreReal t + (1 / 2 : ℝ)⌋₊ : ℝ) - S.centreReal t| ≤ _
  rw [abs_le]
  constructor <;> linarith

theorem mean_le_centre {T : Type} (S : ScaleData T) (t : T) :
    S.mean t ≤ S.cesaro.Λ * ((S.centre t : ℝ) + 1) := by
  have h := (abs_le.mp (S.centre_rounding t)).1
  dsimp [centreReal] at h
  have hh : S.mean t / S.cesaro.Λ ≤ (S.centre t : ℝ) + 1 := by linarith
  exact (div_le_iff₀ S.cesaro.Λ_pos).mp hh |>.trans_eq (mul_comm _ _)

theorem centre_tendsto {T : Type} (S : ScaleData T) {l : Filter T}
    (hm : Tendsto S.mean l atTop) : Tendsto S.centre l atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hm.eventually_ge_atTop (S.cesaro.Λ * (b : ℝ))] with t ht
  apply Nat.le_floor
  change (b : ℝ) ≤ S.mean t / S.cesaro.Λ + 1 / 2
  have h : (b : ℝ) ≤ S.mean t / S.cesaro.Λ :=
    (le_div_iff₀ S.cesaro.Λ_pos).mpr (by simpa only [mul_comm] using ht)
  linarith

/-- A strictly positive gap between the spatial and Bernoulli temporal scales. -/
noncomputable def gap {T : Type} (S : ScaleData T) : ℝ :=
  S.cesaro.Λ * (S.spatial.bounds.B₁⁻¹ - S.spatial.bounds.B₂⁻¹) / 2

theorem gap_pos {T : Type} (S : ScaleData T) : 0 < S.gap := by
  have hi : S.spatial.bounds.B₂⁻¹ < S.spatial.bounds.B₁⁻¹ := by
    exact (inv_lt_inv₀ S.spatial.bounds.B₂_pos S.spatial.bounds.B₁_pos).mpr
      S.spatial.bounds.B₁_lt_B₂
  exact div_pos (mul_pos S.cesaro.Λ_pos (sub_pos.mpr hi)) (by norm_num)

noncomputable def upperConstant {T : Type} (S : ScaleData T) : ℝ :=
  (S.spatial.bounds.L⁻¹) ^ 2 + S.spatial.bounds.U * S.cesaro.Λ

theorem upperConstant_pos {T : Type} (S : ScaleData T) : 0 < S.upperConstant := by
  have hU := S.spatial.bounds.U_pos
  have hΛ := S.cesaro.Λ_pos
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hU hΛ)

theorem variance_upper {T : Type} (S : ScaleData T) (t : T) :
    S.variance t ≤ S.upperConstant * ((S.centre t : ℝ) + 1) := by
  have hs := (S.spatial.secondSum_bounds (S.centre t)).2
  have hc := S.correction_lower t
  have hm := S.mean_le_centre t
  have hU := S.spatial.bounds.U_pos
  dsimp [variance, upperConstant]
  push_cast at hs
  nlinarith

/-- The lower scale bound follows from the Cesàro assumption, without assuming
pointwise convergence or convergence of reciprocal-square averages. -/
theorem variance_lower_eventually {T : Type} (S : ScaleData T) {l : Filter T}
    (hm : Tendsto S.mean l atTop) :
    ∀ᶠ t in l, S.gap * ((S.centre t : ℝ) + 1) ≤ S.variance t := by
  let a := S.cesaro.Λ - S.gap * S.spatial.bounds.B₁
  have ha : a < S.cesaro.Λ := by
    dsimp [a]
    exact sub_lt_self _ (mul_pos S.gap_pos S.spatial.bounds.B₁_pos)
  have havg := (S.cesaro.limit.comp (S.centre_tendsto hm)).eventually (lt_mem_nhds ha)
  filter_upwards [havg] with t ht
  have hs := (S.spatial.secondSum_bounds (S.centre t)).1
  have hc := S.correction_upper t
  have hm := S.mean_le_centre t
  have hB := S.spatial.bounds.B₁_pos
  have hB₂ := S.spatial.bounds.B₂_pos
  have hn : 0 ≤ (S.centre t : ℝ) + 1 := by positivity
  have hrec : a / S.spatial.bounds.B₁ - S.cesaro.Λ / S.spatial.bounds.B₂ = S.gap := by
    dsimp [a, gap]
    field_simp
    ring
  have hsp : a / S.spatial.bounds.B₁ * ((S.centre t : ℝ) + 1) ≤ S.spatial.secondSum (S.centre t) := by
    have hh := mul_le_mul_of_nonneg_left ht.le
      (mul_nonneg (inv_nonneg.mpr hB.le) hn)
    push_cast at hs
    calc
      _ = S.spatial.bounds.B₁⁻¹ * ((S.centre t : ℝ) + 1) * a := by ring
      _ ≤ _ := hh.trans hs
  have htemp : S.correction t ≤ S.cesaro.Λ / S.spatial.bounds.B₂ * ((S.centre t : ℝ) + 1) := by
    exact hc.trans (by apply (div_le_div_of_nonneg_right hm hB₂.le).trans_eq; ring)
  rw [← hrec]
  dsimp [variance]
  nlinarith

theorem variance_pos_eventually {T : Type} (S : ScaleData T) {l : Filter T}
    (hm : Tendsto S.mean l atTop) : ∀ᶠ t in l, 0 < S.variance t := by
  filter_upwards [S.variance_lower_eventually hm] with t ht
  exact (mul_pos S.gap_pos (by positivity)).trans_le ht

theorem sigma_sq_eventually {T : Type} (S : ScaleData T) {l : Filter T}
    (hm : Tendsto S.mean l atTop) : ∀ᶠ t in l, (S.sigma t) ^ 2 = S.variance t := by
  filter_upwards [S.variance_pos_eventually hm] with t ht
  exact Real.sq_sqrt ht.le

theorem sigma_pos_eventually {T : Type} (S : ScaleData T) {l : Filter T}
    (hm : Tendsto S.mean l atTop) : ∀ᶠ t in l, 0 < S.sigma t := by
  filter_upwards [S.variance_pos_eventually hm] with t ht
  exact Real.sqrt_pos.mpr ht

theorem sigma_tendsto {T : Type} (S : ScaleData T) {l : Filter T}
    (hm : Tendsto S.mean l atTop) : Tendsto S.sigma l atTop := by
  have hc : Tendsto (fun t => (S.centre t : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (S.centre_tendsto hm)
  have hv : Tendsto S.variance l atTop := by
    apply tendsto_atTop_mono' l _ (hc.const_mul_atTop S.gap_pos)
    filter_upwards [S.variance_lower_eventually hm] with t ht
    nlinarith [S.gap_pos]
  exact Real.tendsto_sqrt_atTop.comp hv

/-- Proposition 2.3(iv), the comparison between centre and squared fluctuation
scale, with explicit positive constants. -/
theorem centre_sigma_comparison {T : Type} (S : ScaleData T) {l : Filter T}
    (hm : Tendsto S.mean l atTop) :
    ∀ᶠ t in l, (2 * S.upperConstant)⁻¹ * (S.sigma t) ^ 2 ≤ (S.centre t : ℝ) ∧
      (S.centre t : ℝ) ≤ S.gap⁻¹ * (S.sigma t) ^ 2 := by
  filter_upwards [S.variance_lower_eventually hm, S.sigma_sq_eventually hm,
    (S.centre_tendsto hm).eventually_ge_atTop 1] with t hlo hsq hz
  have hz' : (1 : ℝ) ≤ S.centre t := by exact_mod_cast hz
  have hhi := S.variance_upper t
  constructor
  · apply (inv_mul_le_iff₀ (mul_pos (by norm_num) S.upperConstant_pos)).mpr
    nlinarith [S.upperConstant_pos]
  · apply (le_inv_mul_iff₀ S.gap_pos).mpr
    nlinarith [S.gap_pos]

/-- Linear-in-time comparison, once the temporal mean has two-sided linear
bounds. This premise is discharged by both concrete regimes. -/
theorem sigma_sq_linear {T : Type} (S : ScaleData T) {l : Filter T}
    (clock : T → ℝ) (hclock : Tendsto clock l atTop) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ t, a * clock t ≤ S.mean t) (hhi : ∀ t, S.mean t ≤ b * clock t) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ t in l, c₁ * clock t ≤ (S.sigma t) ^ 2 ∧ (S.sigma t) ^ 2 ≤ c₂ * clock t := by
  have hΛ := S.cesaro.Λ_pos
  have hm := tendsto_atTop_mono hlo (hclock.const_mul_atTop ha)
  refine ⟨S.gap * a / S.cesaro.Λ, S.upperConstant * (b / S.cesaro.Λ + 2),
    div_pos (mul_pos S.gap_pos ha) S.cesaro.Λ_pos,
    mul_pos S.upperConstant_pos (by positivity), ?_⟩
  filter_upwards [S.variance_lower_eventually hm, S.sigma_sq_eventually hm,
    hclock.eventually_ge_atTop 1] with t ht hsq htime
  have hmean := S.mean_le_centre t
  have h₁ : a * clock t / S.cesaro.Λ ≤ (S.centre t : ℝ) + 1 := by
    apply (div_le_iff₀ S.cesaro.Λ_pos).mpr
    nlinarith [hlo t]
  have h₂ : (S.centre t : ℝ) + 1 ≤ (b / S.cesaro.Λ + 2) * clock t := by
    have hr := (abs_le.mp (S.centre_rounding t)).2
    have hh := (div_le_div_of_nonneg_right (hhi t) S.cesaro.Λ_pos.le)
    dsimp [centreReal] at hr
    have he : b * clock t / S.cesaro.Λ = b / S.cesaro.Λ * clock t := by ring
    rw [he] at hh
    nlinarith
  constructor
  · calc
      _ = S.gap * (a * clock t / S.cesaro.Λ) := by ring
      _ ≤ S.gap * ((S.centre t : ℝ) + 1) := mul_le_mul_of_nonneg_left h₁ S.gap_pos.le
      _ ≤ _ := hsq ▸ ht
  · calc
      _ ≤ S.upperConstant * ((S.centre t : ℝ) + 1) := hsq ▸ S.variance_upper t
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₂ S.upperConstant_pos.le

/-- Tail suprema in Definition 1.12. Only eventual boundedness is needed. -/
noncomputable def tailSup {T : Type} [Preorder T] (f : T → ℝ) (t : T) : ℝ :=
  sSup (f '' Ici t)

theorem tailSup_tendsto_zero {T : Type} [SemilatticeSup T] [Nonempty T] (f : T → ℝ)
    (hf : ∀ t, 0 ≤ f t) (ht : Tendsto f atTop (𝓝 0)) :
    Tendsto (tailSup f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT⟩ := (Metric.tendsto_atTop.mp ht) (ε / 2) (half_pos hε)
  refine ⟨T₀, fun t ht => ?_⟩
  have hb : BddAbove (f '' Ici t) := ⟨ε / 2, by
    rintro _ ⟨s, hs, rfl⟩
    have h := hT s (ht.trans hs)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf s)] at h
    exact h.le⟩
  have hn : (f '' Ici t).Nonempty := ⟨f t, t, le_rfl, rfl⟩
  have hlo : 0 ≤ tailSup f t := (hf t).trans (le_csSup hb ⟨t, le_rfl, rfl⟩)
  have hhi : tailSup f t ≤ ε / 2 := csSup_le hn (by
    rintro _ ⟨s, hs, rfl⟩
    have h := hT s (ht.trans hs)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf s)] at h
    exact h.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo]
  exact hhi.trans_lt (half_lt_self hε)

noncomputable def gamma {T : Type} [Preorder T] (S : ScaleData T) (t : T) : ℝ :=
  max (tailSup (fun s => |reciprocalAverage S.spatial.rate (S.centre s) - S.cesaro.Λ|) t)
    (tailSup (fun s => (S.sigma s) ^ (-(1 / 2 : ℝ))) t)

noncomputable def psiG {T : Type} [Preorder T] (S : ScaleData T) (t : T) : ℝ :=
  (1 + Real.log (S.gamma t)⁻¹) ^ (-(1 / 4 : ℝ))

theorem gamma_tendsto_zero {T : Type} [SemilatticeSup T] [Nonempty T] (S : ScaleData T)
    (hm : Tendsto S.mean atTop atTop) : Tendsto S.gamma atTop (𝓝 0) := by
  have havg := ((S.cesaro.limit.comp (S.centre_tendsto hm)).sub_const S.cesaro.Λ).abs
  have hs := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (S.sigma_tendsto hm)
  have h₁ := tailSup_tendsto_zero _ (fun _ => abs_nonneg _) (by simpa using havg)
  have h₂ := tailSup_tendsto_zero _ (fun t => Real.rpow_nonneg (Real.sqrt_nonneg _) _) hs
  change Tendsto (fun t => max
    (tailSup (fun s => |reciprocalAverage S.spatial.rate (S.centre s) - S.cesaro.Λ|) t)
    (tailSup (fun s => (S.sigma s) ^ (-(1 / 2 : ℝ))) t)) atTop (𝓝 0)
  simpa only [sigma, max_self] using h₁.max h₂

theorem gamma_pos_eventually {T : Type} [SemilatticeSup T] [Nonempty T] (S : ScaleData T)
    (hm : Tendsto S.mean atTop atTop) : ∀ᶠ t in atTop, 0 < S.gamma t := by
  have hs : Tendsto (fun t => (S.sigma t) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (S.sigma_tendsto hm)
  obtain ⟨T₀, hT⟩ := eventually_atTop.mp (hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [eventually_ge_atTop T₀, S.sigma_pos_eventually hm] with t ht hpos
  have hb : BddAbove ((fun s => (S.sigma s) ^ (-(1 / 2 : ℝ))) '' Ici t) :=
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (hT s (ht.trans hs)).le⟩
  have hself := le_csSup hb (show (S.sigma t) ^ (-(1 / 2 : ℝ)) ∈
    ((fun s => (S.sigma s) ^ (-(1 / 2 : ℝ))) '' Ici t) from ⟨t, le_rfl, rfl⟩)
  exact (Real.rpow_pos_of_pos hpos _).trans_le (hself.trans (le_max_right _ _))

theorem gamma_lt_one_eventually {T : Type} [SemilatticeSup T] [Nonempty T] (S : ScaleData T)
    (hm : Tendsto S.mean atTop atTop) : ∀ᶠ t in atTop, S.gamma t < 1 :=
  (S.gamma_tendsto_zero hm).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))

theorem psiG_tendsto_zero {T : Type} [SemilatticeSup T] [Nonempty T] (S : ScaleData T)
    (hm : Tendsto S.mean atTop atTop) : Tendsto S.psiG atTop (𝓝 0) := by
  have hγ : Tendsto S.gamma atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨S.gamma_tendsto_zero hm, S.gamma_pos_eventually hm⟩
  have hi := tendsto_inv_nhdsGT_zero.comp hγ
  have hl := Real.tendsto_log_atTop.comp hi
  have ha : Tendsto (fun t => 1 + Real.log (S.gamma t)⁻¹) atTop atTop :=
    tendsto_atTop_mono (fun t => by dsimp only [Function.comp_apply]; linarith) hl
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp ha
  exact h

end ScaleData
end CollisionTail
