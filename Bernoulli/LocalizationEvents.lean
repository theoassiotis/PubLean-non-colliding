module
public import Bernoulli.LocalizationPhaseDecay

/-! The integer rounding and endpoint-event inclusions (154) and (149). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory
open scoped Topology
namespace CollisionTail

theorem localization_event_subset {T : Type} [Preorder T] (S : ScaleData T) (t : T) (κ : ℝ)
    (hlo : 0 ≤ (S.centre t : ℝ) - κ * S.intrinsicWidth t) :
    {m : ℕ | κ * S.gamma t * S.sigma t ^ 2 ≤ |(m : ℝ) - (S.centre t : ℝ)|} ⊆
      {m | S.upperBoundary κ t ≤ m} ∪ {m | m ≤ S.lowerBoundary κ t} := by
  intro m hm
  change κ * S.gamma t * S.sigma t ^ 2 ≤ |(m : ℝ) - (S.centre t : ℝ)| at hm
  rcases le_abs.mp hm with h | h
  · left
    apply Nat.ceil_le.mpr
    dsimp [ScaleData.intrinsicWidth]
    linarith
  · right
    apply (Nat.le_floor_iff hlo).mpr
    dsimp [ScaleData.intrinsicWidth] at *
    linarith

theorem outside_window_subset {T : Type} [Preorder T] (S : ScaleData T) (t : T) (κ : ℝ)
    (hwide : κ * S.gamma t ≤ Real.sqrt (S.gamma t)) :
    {m : ℕ | ¬S.inWindow t m} ⊆
      {m : ℕ | κ * S.gamma t * S.sigma t ^ 2 ≤ |(m : ℝ) - (S.centre t : ℝ)|} := by
  intro m hm
  have hh : Real.sqrt (S.gamma t) * S.sigma t ^ 2 < |(m : ℝ) - (S.centre t : ℝ)| :=
    lt_of_not_ge hm
  exact (mul_le_mul_of_nonneg_right hwide (sq_nonneg (S.sigma t))).trans hh.le

theorem LocalizationModel.one_time_localization {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : LocalizationModel T) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∃ TLD : T, ∀ x : ℕ, ∃ Mx : ℝ, 0 < Mx ∧
      ∀ t ≥ TLD,
        (M.law t x).real {m : ℕ | κ * M.scales.gamma t * M.scales.sigma t ^ 2 ≤
          |(m : ℝ) - (M.scales.centre t : ℝ)|} ≤ Mx * Real.exp (-c * M.scales.sigma t) ∧
        (M.law t x).real {m : ℕ | ¬M.scales.inWindow t m} ≤ Mx * Real.exp (-c * M.scales.sigma t) := by
  obtain ⟨κ, A, a, c, hκ, _, ha, hc, ht⟩ := M.phase_decay
  obtain ⟨TLD, hT⟩ := eventually_atTop.mp ht
  refine ⟨κ, c, hκ, hc, TLD, ?_⟩
  intro x
  refine ⟨2 * localizationPrefactor M.scales.spatial x, by positivity [localizationPrefactor_pos M.scales.spatial x], ?_⟩
  intro t ht
  obtain ⟨B, hw, hu, hl⟩ := hT t ht
  have hR := M.scales.spatial.bounds.Rminus_pos
  have htwo : M.scales.spatial.bounds.Rtwo < M.scales.spatial.bounds.Rminus := by
    dsimp [Bounds.Rtwo]
    linarith
  have hw' : |a * M.scales.gamma t| < M.scales.spatial.bounds.Rminus := hw.trans htwo
  have hwneg : |-a * M.scales.gamma t| < M.scales.spatial.bounds.Rminus := by rw [neg_mul, abs_neg]; exact hw'
  have hupper := M.upper_tail_bound t x (M.scales.upperBoundary κ t) (-a * M.scales.gamma t) hwneg
    (show -a * M.scales.gamma t ≤ 0 by nlinarith [B.gamma_pos])
  have hlower := M.lower_tail_bound t x (M.scales.lowerBoundary κ t) (a * M.scales.gamma t) hw'
    (show 0 ≤ a * M.scales.gamma t by have hg := B.gamma_pos; positivity)
  have hpref := (localizationPrefactor_pos M.scales.spatial x).le
  have hup := hupper.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) hpref)
  have hlo := hlower.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) hpref)
  let _ := M.probability t x
  have hevent := measureReal_mono (μ := M.law t x) (localization_event_subset M.scales t κ B.lower_nonneg)
  have hsum := measureReal_union_le (μ := M.law t x)
    {m | M.scales.upperBoundary κ t ≤ m} {m | m ≤ M.scales.lowerBoundary κ t}
  have hmain : (M.law t x).real {m : ℕ | κ * M.scales.gamma t * M.scales.sigma t ^ 2 ≤
        |(m : ℝ) - (M.scales.centre t : ℝ)|} ≤
        (2 * localizationPrefactor M.scales.spatial x) * Real.exp (-c * M.scales.sigma t) := by
    exact (hevent.trans hsum).trans (by nlinarith [hup, hlo])
  exact ⟨hmain, (measureReal_mono (μ := M.law t x) (outside_window_subset M.scales t κ B.wider_window)).trans hmain⟩

end CollisionTail
