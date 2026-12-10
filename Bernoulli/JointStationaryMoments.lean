module
public import Bernoulli.StationaryMomentBound

/-! The window-restricted Euclidean moment, requiring only coordinate laws. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

structure HasCoordinateLaws {Ω : Type} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (Y : Ω → Fin N → ℕ) (law : Fin N → Measure ℕ) : Prop where
  measurable : ∀ i, Measurable (fun ω => Y ω i)
  map_eq : ∀ i, μ.map (fun ω => Y ω i) = law i

/-- The independently defined finite product law has the required marginals. -/
theorem HasCoordinateLaws.pi {N : ℕ} (law : Fin N → Measure ℕ)
    [∀ i, IsProbabilityMeasure (law i)] : HasCoordinateLaws (Measure.pi law) id law where
  measurable := fun i => measurable_pi_apply i
  map_eq := fun i => (measurePreserving_eval (μ := law) i).map_eq

 theorem HasCoordinateLaws.integrable {Ω : Type} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {Y : Ω → Fin N → ℕ} {law : Fin N → Measure ℕ}
    (P : HasCoordinateLaws μ Y law) (i : Fin N) (f : ℕ → ℝ)
    (hi : Integrable f (law i)) : Integrable (fun ω => f (Y ω i)) μ := by
  rw [← P.map_eq i] at hi
  exact (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
    (P.measurable i).aemeasurable).mp hi

 theorem HasCoordinateLaws.integral {Ω : Type} [MeasurableSpace Ω] {N : ℕ}
    {μ : Measure Ω} {Y : Ω → Fin N → ℕ} {law : Fin N → Measure ℕ}
    (P : HasCoordinateLaws μ Y law) (i : Fin N) (f : ℕ → ℝ) :
    (∫ ω, f (Y ω i) ∂μ) = ∫ m, f m ∂law i := by
  rw [← P.map_eq i]
  exact (integral_map (P.measurable i).aemeasurable (measurable_of_countable f).aestronglyMeasurable).symm

noncomputable def windowMoment {T : Type} [Preorder T] {N : ℕ} (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) (p : ℝ) (t : T) (y : Fin N → ℕ) : ℝ := by
  classical
  exact if ∀ i, S.inWindow t (y i) then ‖stationaryVector S phase t y‖ ^ p else 0

 theorem window_moment_domination {T : Type} [Preorder T] {N : ℕ} (M : InverseRateMomentModel T)
    (S : ScaleData T) (phase : T → ℕ → ℂ → ℂ) (p : ℝ) (hp : 2 ≤ p)
    (K : ℝ) (hK : 0 ≤ K) (t : T)
    (hb : ∀ m, S.inWindow t m → ‖stationaryShift S phase t m‖ ≤ K * M.normalizedSlope t m)
    (y : Fin N → ℕ) :
    windowMoment S phase p t y ≤
      ((N : ℝ) ^ (p / 2 - 1) * K ^ p) * ∑ i, (M.normalizedSlope t (y i)) ^ p := by
  have hpow : 0 ≤ (N : ℝ) ^ (p / 2 - 1) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  unfold windowMoment
  split_ifs with hwin
  · have hh := euclidean_rpow_le_sum (stationaryVector S phase t y) p hp
    apply hh.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hpow
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hcoord : |(stationaryVector S phase t y) i| ≤ K * M.normalizedSlope t (y i) := by
      exact (Complex.abs_re_le_norm _).trans (hb (y i) (hwin i))
    have hr := Real.rpow_le_rpow (abs_nonneg _) hcoord (by linarith : 0 ≤ p)
    rwa [Real.mul_rpow hK (M.normalizedSlope_nonneg t (y i))] at hr
  · exact mul_nonneg (mul_nonneg hpow (Real.rpow_nonneg hK _))
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (M.normalizedSlope_nonneg t (y i)) _)

 theorem stationary_window_moments {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : InverseRateMomentModel T) (S : ScaleData T) (phase : T → ℕ → ℂ → ℂ)
    (P : StationaryProperties S phase) (hm : Tendsto S.mean atTop atTop)
    (hslope : ∀ t m, S.slope t m = M.slope t m)
    (hlinear : ∃ d : ℝ, 0 < d ∧ ∀ᶠ t in atTop, d * (1 + M.clock t) ≤ S.sigma t ^ 2)
    (N : ℕ) (p : ℝ) (hp : 2 ≤ p) :
    ∃ T₀ : T, ∀ x : Fin N → ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ≥ T₀,
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → Fin N → ℕ),
      HasCoordinateLaws μ Y (fun i => M.law t (x i)) →
        Integrable (fun ω => windowMoment S phase p t (Y ω)) μ ∧
          (∫ ω, windowMoment S phase p t (Y ω) ∂μ) ≤ C := by
  obtain ⟨K, hK, ht⟩ := stationary_normalized_domination M S phase P hm hslope hlinear
  obtain ⟨T₀, hT⟩ := eventually_atTop.mp ht
  refine ⟨T₀, ?_⟩
  intro x
  have hp₀ : 0 < p := by linarith
  choose C hC hc using (fun i : Fin N => M.normalized_moments (x i) p hp₀)
  let A := (N : ℝ) ^ (p / 2 - 1) * K ^ p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨A * (∑ i, C i) + 1, by positivity, ?_⟩
  intro t ht Ω _ μ Y PY
  have hi (i : Fin N) : Integrable (fun ω => (M.normalizedSlope t (Y ω i)) ^ p) μ :=
    PY.integrable i _ (hc i t).1
  have hiSum : Integrable (fun ω => ∑ i, (M.normalizedSlope t (Y ω i)) ^ p) μ :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hiA := hiSum.const_mul A
  have hb (ω : Ω) := window_moment_domination M S phase p hp K hK.le t (hT t ht) (Y ω)
  have hmY : Measurable Y := Measurable.of_eval PY.measurable
  have hmeas := (measurable_of_countable (windowMoment S phase p t)).comp hmY
  have hiWin : Integrable (fun ω => windowMoment S phase p t (Y ω)) μ :=
    hiA.mono' hmeas.aestronglyMeasurable (Eventually.of_forall (fun ω => by
      have hn : 0 ≤ windowMoment S phase p t (Y ω) := by unfold windowMoment; split_ifs <;> positivity
      simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb ω))
  refine ⟨hiWin, (integral_mono hiWin hiA hb).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  have hh : (∑ i, ∫ ω, (M.normalizedSlope t (Y ω i)) ^ p ∂μ) ≤ ∑ i, C i := by
    apply Finset.sum_le_sum
    intro i _
    rw [PY.integral i (fun m => (M.normalizedSlope t m) ^ p)]
    exact (hc i t).2
  have := mul_le_mul_of_nonneg_left hh hA
  linarith

end CollisionTail
