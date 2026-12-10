module
public import Bernoulli.LocalizationSummability

/-! Localization applies to every realization of the checked endpoint laws;
it does not require independence of endpoint events. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory
open scoped Topology NNReal
namespace CollisionTail

structure HasEndpointLaws {T Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : T → Ω → ℕ) (law : T → Measure ℕ) : Prop where
  measurable : ∀ t, Measurable (X t)
  map_eq : ∀ t, μ.map (X t) = law t

theorem HasEndpointLaws.probability_eq {T Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : T → Ω → ℕ} {law : T → Measure ℕ} (P : HasEndpointLaws μ X law)
    (t : T) (A : Set ℕ) : μ.real ((X t) ⁻¹' A) = (law t).real A := by
  have he := Measure.map_apply (μ := μ) (P.measurable t) (Set.to_countable A).measurableSet
  rw [P.map_eq t] at he
  exact congrArg ENNReal.toReal he.symm

theorem ScaleData.sigma_sq_mean_lower {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t in atTop, d * S.mean t ≤ S.sigma t ^ 2 := by
  obtain ⟨d, _, hd, _, ht⟩ := S.sigma_sq_linear S.mean hm 1 1 (by norm_num) (by norm_num)
    (fun _ => by simp) (fun _ => by simp)
  exact ⟨d, hd, ht.mono fun _ h => h.1⟩

theorem Discrete.sigma_sq_time_lower (E : Discrete) (C : Cesaro E.rate) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, d * (n : ℝ) ≤ (E.scales C).sigma n ^ 2 := by
  obtain ⟨d, hd, ht⟩ := (E.scales C).sigma_sq_mean_lower E.meanSum_tendsto
  have ha : 0 < min E.bounds.L E.bounds.U⁻¹ := lt_min E.bounds.L_pos (inv_pos.mpr E.bounds.U_pos)
  refine ⟨d * min E.bounds.L E.bounds.U⁻¹, mul_pos hd ha, ?_⟩
  filter_upwards [ht] with n hn
  have hh := mul_le_mul_of_nonneg_left (E.meanSum_lower n) hd.le
  calc
    _ = d * ((n : ℝ) * min E.bounds.L E.bounds.U⁻¹) := by ring
    _ ≤ d * E.meanSum n := hh
    _ ≤ _ := hn

theorem nnreal_nat_tendsto : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := by
  exact tendsto_natCast_atTop_atTop

theorem Spatial.sigma_sq_time_lower (E : Spatial) (C : Cesaro E.rate) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, d * (n : ℝ) ≤ (E.scales C).sigma (n : ℝ≥0) ^ 2 := by
  obtain ⟨d, hd, ht⟩ := (E.scales C).sigma_sq_mean_lower (E.mean_tendsto C)
  exact ⟨d, hd, nnreal_nat_tendsto.eventually ht⟩

theorem Discrete.proposition_3_3_ae {Ω : Type} [MeasurableSpace Ω] (E : Discrete) (C : Cesaro E.rate)
    (x : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℕ)
    (P : HasEndpointLaws μ X (fun n => (Mixed.endpointLaw E.toMixed 0 n x).toMeasure)) :
    ∀ᵐ ω ∂μ, ∃ T₀ : ℕ, ∀ n ≥ T₀, (E.scales C).inWindow n (X n ω) := by
  obtain ⟨κ, c, _, hc, TLD, ht⟩ := E.proposition_3_2 C
  obtain ⟨Mx, _, hM⟩ := ht x
  obtain ⟨d, hd, hlinear⟩ := E.sigma_sq_time_lower C
  have hb : ∀ᶠ n in atTop, μ.real {ω | ¬(E.scales C).inWindow n (X n ω)} ≤
      Mx * Real.exp (-c * (E.scales C).sigma n) := by
    filter_upwards [eventually_ge_atTop TLD] with n hn
    exact (P.probability_eq n {m | ¬(E.scales C).inWindow n m}).trans_le (hM n hn).2
  have hae := ae_eventually_of_exp_bound μ (fun n => {ω | ¬(E.scales C).inWindow n (X n ω)})
    (E.scales C).sigma (fun _ => Real.sqrt_nonneg _) d c Mx hd hc hlinear hb
  filter_upwards [hae] with ω hω
  obtain ⟨T₀, hT⟩ := eventually_atTop.mp hω
  exact ⟨T₀, fun n hn => not_not.mp (hT n hn)⟩

end CollisionTail
