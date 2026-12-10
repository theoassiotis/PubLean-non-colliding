module
public import Bernoulli.UnitInterpolation

/-! Almost-sure localization of all real times, for any monotone path
realization of the pure-birth endpoint and unit transition laws. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory
open scoped Topology NNReal
namespace CollisionTail

theorem two_pow_ceil_bound (σ : ℝ) :
    (2 : ℝ) ^ (⌈σ⌉₊) = Real.exp (Real.log 2 * (⌈σ⌉₊ : ℝ)) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem unit_increment_exp_bound {Ω : Type} [MeasurableSpace Ω] (E : Spatial)
    (C : Cesaro E.rate) (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℕ)
    (hm : ∀ t, Measurable (X t)) (P : HasUnitBirthTransitions E μ X) (n : ℕ) :
    μ.real {ω | X (n : ℝ≥0) ω + ⌈(E.scales C).sigma (n : ℝ≥0)⌉₊ ≤ X ((n + 1 : ℕ) : ℝ≥0) ω} ≤
      Real.exp E.bounds.B₁ * Real.exp (-Real.log 2 * (E.scales C).sigma (n : ℝ≥0)) := by
  have hh := unit_increment_bound E μ X hm P n ⌈(E.scales C).sigma (n : ℝ≥0)⌉₊
  rw [two_pow_ceil_bound, div_eq_mul_inv, ← Real.exp_neg] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have hc := Nat.le_ceil ((E.scales C).sigma (n : ℝ≥0))
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  nlinarith

theorem Spatial.proposition_3_3_ae {Ω : Type} [MeasurableSpace Ω] (E : Spatial) (C : Cesaro E.rate)
    (x : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℕ)
    (P : HasEndpointLaws μ X (fun t => PureBirth.law E.toPureBirth t x))
    (J : HasUnitBirthTransitions E μ X) (hmono : ∀ᵐ ω ∂μ, Monotone (fun t => X t ω)) :
    ∀ᵐ ω ∂μ, ∃ T₀ : ℝ≥0, ∀ s ≥ T₀, (E.scales C).inWindow s (X s ω) := by
  obtain ⟨κ, c, hκ, hc, TLD, ht⟩ := E.proposition_3_2 C
  obtain ⟨Mx, _, hM⟩ := ht x
  obtain ⟨d, hd, hlinear⟩ := E.sigma_sq_time_lower C
  let σ := fun n : ℕ => (E.scales C).sigma (n : ℝ≥0)
  let badEndpoint := fun n : ℕ => {ω | κ * (E.scales C).gamma (n : ℝ≥0) * σ n ^ 2 ≤
    |(X (n : ℝ≥0) ω : ℝ) - ((E.scales C).centre (n : ℝ≥0) : ℝ)|}
  have hb : ∀ᶠ n in atTop, μ.real (badEndpoint n) ≤ Mx * Real.exp (-c * σ n) := by
    filter_upwards [nnreal_nat_tendsto.eventually (eventually_ge_atTop TLD)] with n hn
    exact (P.probability_eq (n : ℝ≥0) {m | κ * (E.scales C).gamma (n : ℝ≥0) * σ n ^ 2 ≤
      |(m : ℝ) - ((E.scales C).centre (n : ℝ≥0) : ℝ)|}).trans_le (hM (n : ℝ≥0) hn).1
  have hep := ae_eventually_of_exp_bound μ badEndpoint σ (fun _ => Real.sqrt_nonneg _) d c Mx hd hc hlinear hb
  let badJump := fun n : ℕ => {ω | X (n : ℝ≥0) ω + ⌈σ n⌉₊ ≤ X ((n + 1 : ℕ) : ℝ≥0) ω}
  have hjb : ∀ᶠ n in atTop, μ.real (badJump n) ≤
      Real.exp E.bounds.B₁ * Real.exp (-Real.log 2 * σ n) :=
    Eventually.of_forall (fun n => unit_increment_exp_bound E C μ X P.measurable J n)
  have hjp := ae_eventually_of_exp_bound μ badJump σ (fun _ => Real.sqrt_nonneg _) d (Real.log 2)
    (Real.exp E.bounds.B₁) hd (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hlinear hjb
  obtain ⟨Ndet, hdet⟩ := eventually_atTop.mp (E.unit_localization_eventually C κ hκ)
  filter_upwards [hep, hjp, hmono] with ω hep hjp hmono
  obtain ⟨Nep, hep⟩ := eventually_atTop.mp hep
  obtain ⟨Njp, hjp⟩ := eventually_atTop.mp hjp
  let N₀ := max Ndet (max Nep Njp)
  refine ⟨(N₀ : ℝ≥0), ?_⟩
  intro s hs
  let n := ⌊(s : ℝ)⌋₊
  have hn : N₀ ≤ n := (Nat.le_floor_iff s.property).mpr (by exact_mod_cast hs)
  have hnDet : Ndet ≤ n := (le_max_left _ _).trans hn
  have hnEp : Nep ≤ n + 1 := (le_max_left Nep Njp).trans ((le_max_right Ndet _).trans (hn.trans (Nat.le_succ _)))
  have hnJp : Njp ≤ n := (le_max_right Nep Njp).trans ((le_max_right Ndet _).trans hn)
  have hinterval : s ∈ Icc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) := by
    constructor
    · exact_mod_cast (Nat.floor_le s.property)
    · have hh := (Nat.lt_floor_add_one (s : ℝ)).le
      exact_mod_cast hh
  have hgoodEndpoint : |(X ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) -
      ((E.scales C).centre ((n + 1 : ℕ) : ℝ≥0) : ℝ)| <
        κ * (E.scales C).gamma ((n + 1 : ℕ) : ℝ≥0) * (E.scales C).sigma ((n + 1 : ℕ) : ℝ≥0) ^ 2 :=
    lt_of_not_ge (hep (n + 1) hnEp)
  exact (hdet n hnDet).interpolate E C κ hκ n (fun t => X t ω) hmono hgoodEndpoint
    (hjp n hnJp) s hinterval

end CollisionTail
