module

public import Bernoulli.DeterministicScales

/-! The concrete continuous and mixed discrete schedules satisfy every premise
of the shared deterministic scale theorems under exactly (A1) and (A2). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology NNReal

namespace CollisionTail

noncomputable def Discrete.meanIncrement (E : Discrete) (t : ℕ) : ℝ :=
  if E.geometric t then E.beta t else E.alpha t

noncomputable def Discrete.varianceIncrement (E : Discrete) (t : ℕ) : ℝ :=
  if E.geometric t then -(E.beta t) ^ 2 else (E.alpha t) ^ 2

noncomputable def Discrete.meanSum (E : Discrete) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, E.meanIncrement k

noncomputable def Discrete.correctionSum (E : Discrete) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, E.varianceIncrement k

theorem Discrete.meanIncrement_nonneg (E : Discrete) (t : ℕ) : 0 ≤ E.meanIncrement t := by
  cases h : E.geometric t <;> simp only [meanIncrement, h, Bool.false_eq_true, ↓reduceIte]
  · exact (E.alpha_pos t).le
  · exact (E.beta_pos t).le

theorem Discrete.increment_correction_bounds (E : Discrete) (t : ℕ) :
    -E.bounds.U * E.meanIncrement t ≤ E.varianceIncrement t ∧
      E.varianceIncrement t ≤ E.meanIncrement t / E.bounds.B₂ := by
  have hU := E.bounds.U_pos
  have hB := E.bounds.B₂_pos
  have ha := E.alpha_pos t
  have hb := E.beta_pos t
  have ha' := (E.alpha_upper t).le
  have hb' := (E.beta_upper t).le
  cases h : E.geometric t <;>
    simp only [meanIncrement, varianceIncrement, h, Bool.false_eq_true, ↓reduceIte]
  · constructor
    · nlinarith
    · have hh := mul_le_mul_of_nonneg_left ha' ha.le
      simpa only [pow_two, div_eq_mul_inv] using hh
  · constructor
    · nlinarith
    · have hh : 0 ≤ E.beta t / E.bounds.B₂ := div_nonneg hb.le hB.le
      nlinarith [sq_nonneg (E.beta t)]

theorem Discrete.meanSum_nonneg (E : Discrete) (t : ℕ) : 0 ≤ E.meanSum t :=
  Finset.sum_nonneg (fun k _ => E.meanIncrement_nonneg k)

theorem Discrete.correctionSum_bounds (E : Discrete) (t : ℕ) :
    -E.bounds.U * E.meanSum t ≤ E.correctionSum t ∧
      E.correctionSum t ≤ E.meanSum t / E.bounds.B₂ := by
  constructor
  · unfold meanSum correctionSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => (E.increment_correction_bounds k).1)
  · unfold meanSum correctionSum
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun k _ => (E.increment_correction_bounds k).2)

theorem Discrete.meanSum_lower (E : Discrete) (t : ℕ) :
    (t : ℝ) * min E.bounds.L E.bounds.U⁻¹ ≤ E.meanSum t := by
  calc
    _ = ∑ _k ∈ Finset.range t, min E.bounds.L E.bounds.U⁻¹ := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      cases h : E.geometric k <;> simp only [meanIncrement, h, Bool.false_eq_true, ↓reduceIte]
      · exact (min_le_right _ _).trans (E.alpha_lower k).le
      · exact (min_le_left _ _).trans (E.beta_lower k).le

theorem Discrete.meanSum_tendsto (E : Discrete) : Tendsto E.meanSum atTop atTop := by
  have hc : 0 < min E.bounds.L E.bounds.U⁻¹ :=
    lt_min E.bounds.L_pos (inv_pos.mpr E.bounds.U_pos)
  exact tendsto_atTop_mono E.meanSum_lower (tendsto_natCast_atTop_atTop.atTop_mul_const hc)

/-- Definitions 1.11--1.12 in mixed discrete time. -/
noncomputable def Discrete.scales (E : Discrete) (C : Cesaro E.rate) : ScaleData ℕ where
  spatial := E.toSpatial
  cesaro := C
  mean := E.meanSum
  correction := E.correctionSum
  mean_nonneg := E.meanSum_nonneg
  correction_lower := fun t => (E.correctionSum_bounds t).1
  correction_upper := fun t => (E.correctionSum_bounds t).2

/-- Definitions 1.11--1.12 in continuous time. -/
noncomputable def Spatial.scales (E : Spatial) (C : Cesaro E.rate) : ScaleData ℝ≥0 where
  spatial := E
  cesaro := C
  mean := fun t => t
  correction := fun _ => 0
  mean_nonneg := fun t => t.property
  correction_lower := fun t => by
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg E.bounds.U_pos.le t.property)
  correction_upper := fun t => div_nonneg t.property E.bounds.B₂_pos.le

theorem Spatial.mean_tendsto (E : Spatial) (C : Cesaro E.rate) :
    Tendsto (E.scales C).mean atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id

/-- The deterministic-scale part of Proposition 2.3(iv) and the eventual
positivity needed for the asymptotic estimates, in the discrete regime. -/
theorem Discrete.deterministic_scales (E : Discrete) (C : Cesaro E.rate) :
    (∀ᶠ t in atTop, 0 < (E.scales C).sigma t) ∧
    Tendsto (E.scales C).sigma atTop atTop ∧
    (∀ᶠ t in atTop,
      (2 * (E.scales C).upperConstant)⁻¹ * ((E.scales C).sigma t) ^ 2 ≤ ((E.scales C).centre t : ℝ) ∧
      ((E.scales C).centre t : ℝ) ≤ (E.scales C).gap⁻¹ * ((E.scales C).sigma t) ^ 2) ∧
    (∀ᶠ t in atTop, 0 < (E.scales C).gamma t ∧ (E.scales C).gamma t < 1) ∧
    Tendsto (E.scales C).gamma atTop (𝓝 0) ∧ Tendsto (E.scales C).psiG atTop (𝓝 0) := by
  let S := E.scales C
  have hm : Tendsto S.mean atTop atTop := E.meanSum_tendsto
  exact ⟨S.sigma_pos_eventually hm, S.sigma_tendsto hm, S.centre_sigma_comparison hm,
    (S.gamma_pos_eventually hm).and (S.gamma_lt_one_eventually hm),
    S.gamma_tendsto_zero hm, S.psiG_tendsto_zero hm⟩

/-- The same scale conclusions in the continuous-time regime. -/
theorem Spatial.deterministic_scales (E : Spatial) (C : Cesaro E.rate) :
    (∀ᶠ t in atTop, 0 < (E.scales C).sigma t) ∧
    Tendsto (E.scales C).sigma atTop atTop ∧
    (∀ᶠ t in atTop,
      (2 * (E.scales C).upperConstant)⁻¹ * ((E.scales C).sigma t) ^ 2 ≤ ((E.scales C).centre t : ℝ) ∧
      ((E.scales C).centre t : ℝ) ≤ (E.scales C).gap⁻¹ * ((E.scales C).sigma t) ^ 2) ∧
    (∀ᶠ t in atTop, 0 < (E.scales C).gamma t ∧ (E.scales C).gamma t < 1) ∧
    Tendsto (E.scales C).gamma atTop (𝓝 0) ∧ Tendsto (E.scales C).psiG atTop (𝓝 0) := by
  let S := E.scales C
  have hm : Tendsto S.mean atTop atTop := E.mean_tendsto C
  exact ⟨S.sigma_pos_eventually hm, S.sigma_tendsto hm, S.centre_sigma_comparison hm,
    (S.gamma_pos_eventually hm).and (S.gamma_lt_one_eventually hm),
    S.gamma_tendsto_zero hm, S.psiG_tendsto_zero hm⟩

theorem Discrete.meanIncrement_paper (E : Discrete) (t : ℕ) :
    E.meanIncrement t = E.alpha t * (1 - (Mixed.tau E.toMixed t : ℝ)) +
      E.beta t * (Mixed.tau E.toMixed t : ℝ) := by
  cases h : E.geometric t <;> simp [meanIncrement, Mixed.tau, Discrete.toMixed, h]

theorem Discrete.varianceIncrement_paper (E : Discrete) (t : ℕ) :
    E.varianceIncrement t = (E.alpha t) ^ 2 * (1 - (Mixed.tau E.toMixed t : ℝ)) -
      (E.beta t) ^ 2 * (Mixed.tau E.toMixed t : ℝ) := by
  cases h : E.geometric t <;> simp [varianceIncrement, Mixed.tau, Discrete.toMixed, h]

theorem Discrete.meanSum_upper (E : Discrete) (t : ℕ) :
    E.meanSum t ≤ (E.bounds.B₂⁻¹ + E.bounds.U) * (t : ℝ) := by
  have hB := inv_pos.mpr E.bounds.B₂_pos
  have hU := E.bounds.U_pos
  calc
    _ ≤ ∑ _k ∈ Finset.range t, (E.bounds.B₂⁻¹ + E.bounds.U) := by
      apply Finset.sum_le_sum
      intro k _
      cases h : E.geometric k <;> simp only [meanIncrement, h, Bool.false_eq_true, ↓reduceIte]
      · linarith [E.alpha_upper k]
      · linarith [E.beta_upper k]
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem Discrete.sigma_sq_linear (E : Discrete) (C : Cesaro E.rate) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ (t : ℕ) in atTop,
      c₁ * (t : ℝ) ≤ ((E.scales C).sigma t) ^ 2 ∧ ((E.scales C).sigma t) ^ 2 ≤ c₂ * (t : ℝ) := by
  apply (E.scales C).sigma_sq_linear (fun t : ℕ => (t : ℝ)) tendsto_natCast_atTop_atTop
    (min E.bounds.L E.bounds.U⁻¹) (E.bounds.B₂⁻¹ + E.bounds.U)
  · exact lt_min E.bounds.L_pos (inv_pos.mpr E.bounds.U_pos)
  · exact add_pos (inv_pos.mpr E.bounds.B₂_pos) E.bounds.U_pos
  · intro t
    simpa only [Discrete.scales, mul_comm] using E.meanSum_lower t
  · exact E.meanSum_upper

theorem Spatial.sigma_sq_linear (E : Spatial) (C : Cesaro E.rate) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ (t : ℝ≥0) in atTop,
      c₁ * (t : ℝ) ≤ ((E.scales C).sigma t) ^ 2 ∧ ((E.scales C).sigma t) ^ 2 ≤ c₂ * (t : ℝ) := by
  apply (E.scales C).sigma_sq_linear (fun t : ℝ≥0 => (t : ℝ))
    (E.mean_tendsto C) 1 1 (by norm_num) (by norm_num)
  · intro t
    simp [Spatial.scales]
  · intro t
    simp [Spatial.scales]

end CollisionTail
