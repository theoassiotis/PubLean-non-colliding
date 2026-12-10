module
public import Bernoulli.JointStationaryMoments

/-! Proposition 3.4, equations (183)--(184), for every real p ≥ 2,
continuous time and arbitrary mixed discrete schedules. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem Spatial.phase_first_norm (E : Spatial) (t : ℝ≥0) (m : ℕ) :
    ‖iteratedDeriv 1 (E.phase t m) 0‖ = |E.momentModel.slope t m| := by
  rw [E.phase_iteratedDeriv t m 0 (mem_ball_self E.bounds.Rminus_pos),
    Spatial.phaseJet, LogPhase.jet_one_zero, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  simp only [neg_div, one_div, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => (E.rate k)⁻¹) (m + 1)]
  dsimp [InverseRateMomentModel.slope, Spatial.momentModel, inverseRateCoordinate]
  ring

 theorem Discrete.phase_first_norm (E : Discrete) (t m : ℕ) :
    ‖iteratedDeriv 1 (E.phase t m) 0‖ = |E.momentModel.slope t m| := by
  rw [E.phase_iteratedDeriv t m 0 (mem_ball_self E.bounds.Rminus_pos),
    Discrete.phaseJet, LogPhase.jet_one_zero, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_div, one_div,
    Finset.sum_neg_distrib, Discrete.temporalWeight_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => (E.rate k)⁻¹) (m + 1),
    Fin.sum_univ_eq_sum_range (fun k => E.meanIncrement k) t]
  dsimp [InverseRateMomentModel.slope, Discrete.momentModel, inverseRateCoordinate, Discrete.meanSum]
  ring

 theorem InverseRateMomentModel.coordinate_moments {T : Type} (M : InverseRateMomentModel T)
    (N : ℕ) (x : Fin N → ℕ) (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t,
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → Fin N → ℕ),
      HasCoordinateLaws μ Y (fun i => M.law t (x i)) → ∀ i,
        Integrable (fun ω => |M.slope t (Y ω i)| ^ p) μ ∧
        (∫ ω, |M.slope t (Y ω i)| ^ p ∂μ) ≤ C * (1 + M.clock t) ^ (p / 2) := by
  choose C hC hc using (fun i : Fin N => M.moments (x i) p hp)
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨(∑ i, C i) + 1, by positivity, ?_⟩
  intro t Ω _ μ Y P i
  refine ⟨P.integrable i _ (hc i t).1, ?_⟩
  rw [P.integral i (fun m => |M.slope t m| ^ p)]
  apply (hc i t).2.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith [M.clock_nonneg t]) _)
  have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hC j).le) (Finset.mem_univ i)
  linarith

/-- (183), (A1) alone, with a common constant for every coordinate. -/
 theorem Spatial.proposition_3_4_183 (E : Spatial) (N : ℕ) (x : Fin N → ℕ)
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0,
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → Fin N → ℕ),
      HasCoordinateLaws μ Y (fun i => PureBirth.law E.toPureBirth t (x i)) → ∀ i,
        Integrable (fun ω => ‖iteratedDeriv 1 (E.phase t (Y ω i)) 0‖ ^ p) μ ∧
        (∫ ω, ‖iteratedDeriv 1 (E.phase t (Y ω i)) 0‖ ^ p ∂μ) ≤ C * (1 + (t : ℝ)) ^ (p / 2) := by
  simp_rw [E.phase_first_norm]
  exact E.momentModel.coordinate_moments N x p (by linarith)

/-- (183), arbitrary Bernoulli/geometric schedules under (A1). -/
 theorem Discrete.proposition_3_4_183 (E : Discrete) (N : ℕ) (x : Fin N → ℕ)
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → Fin N → ℕ),
      HasCoordinateLaws μ Y (fun i => (Mixed.endpointLaw E.toMixed 0 t (x i)).toMeasure) → ∀ i,
        Integrable (fun ω => ‖iteratedDeriv 1 (E.phase t (Y ω i)) 0‖ ^ p) μ ∧
        (∫ ω, ‖iteratedDeriv 1 (E.phase t (Y ω i)) 0‖ ^ p ∂μ) ≤ C * (1 + (t : ℝ)) ^ (p / 2) := by
  simp_rw [E.phase_first_norm]
  exact E.momentModel.coordinate_moments N x p (by linarith)

 theorem one_add_clock_lower {T : Type} [Preorder T] (clock σ : T → ℝ)
    (hclock : Tendsto clock atTop atTop)
    (hlinear : ∃ d : ℝ, 0 < d ∧ ∀ᶠ t in atTop, d * clock t ≤ σ t ^ 2) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t in atTop, d * (1 + clock t) ≤ σ t ^ 2 := by
  obtain ⟨d, hd, ht⟩ := hlinear
  refine ⟨d / 2, half_pos hd, ?_⟩
  filter_upwards [ht, hclock.eventually (eventually_ge_atTop 1)] with t ht hclock
  nlinarith

/-- (184), including a threshold independent of the initial configuration. -/
 theorem Spatial.proposition_3_4_184 (E : Spatial) (C : Cesaro E.rate) (N : ℕ)
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ T₀ : ℝ≥0, ∀ x : Fin N → ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t ≥ T₀,
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → Fin N → ℕ),
      HasCoordinateLaws μ Y (fun i => PureBirth.law E.toPureBirth t (x i)) →
        Integrable (fun ω => windowMoment (E.scales C) E.phase p t (Y ω)) μ ∧
        (∫ ω, windowMoment (E.scales C) E.phase p t (Y ω) ∂μ) ≤ K := by
  apply stationary_window_moments E.momentModel (E.scales C) E.phase
    (E.proposition_2_4 C) (E.mean_tendsto C) _ _ N p hp
  · intro t m
    rfl
  · apply one_add_clock_lower (fun t : ℝ≥0 => (t : ℝ)) (E.scales C).sigma
    · exact E.mean_tendsto C
    · obtain ⟨d, _, hd, _, ht⟩ := E.sigma_sq_linear C
      exact ⟨d, hd, ht.mono fun _ h => h.1⟩

/-- (184), arbitrary mixed schedules; the vector norm is the Euclidean norm. -/
 theorem Discrete.proposition_3_4_184 (E : Discrete) (C : Cesaro E.rate) (N : ℕ)
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ T₀ : ℕ, ∀ x : Fin N → ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t ≥ T₀,
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → Fin N → ℕ),
      HasCoordinateLaws μ Y (fun i => (Mixed.endpointLaw E.toMixed 0 t (x i)).toMeasure) →
        Integrable (fun ω => windowMoment (E.scales C) E.phase p t (Y ω)) μ ∧
        (∫ ω, windowMoment (E.scales C) E.phase p t (Y ω) ∂μ) ≤ K := by
  apply stationary_window_moments E.momentModel (E.scales C) E.phase
    (E.proposition_2_4 C) E.meanSum_tendsto _ _ N p hp
  · intro t m
    rfl
  · apply one_add_clock_lower (fun t : ℕ => (t : ℝ)) (E.scales C).sigma tendsto_natCast_atTop_atTop
    obtain ⟨d, _, hd, _, ht⟩ := E.sigma_sq_linear C
    exact ⟨d, hd, ht.mono fun _ h => h.1⟩

/-- Equation (183) under the actual independent endpoint product measure. -/
theorem Spatial.proposition_3_4_183_paper (E : Spatial) (N : ℕ) (x : Fin N → ℕ)
    (p : ℝ) (hp : 2 ≤ p) : ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ≥0) (i : Fin N),
      Integrable (fun y : Fin N → ℕ => ‖iteratedDeriv 1 (E.phase t (y i)) 0‖ ^ p)
        (Measure.pi (fun j => PureBirth.law E.toPureBirth t (x j))) ∧
      (∫ y : Fin N → ℕ, ‖iteratedDeriv 1 (E.phase t (y i)) 0‖ ^ p
        ∂Measure.pi (fun j => PureBirth.law E.toPureBirth t (x j))) ≤ K * (1 + (t : ℝ)) ^ (p / 2) := by
  obtain ⟨K, hK, ht⟩ := E.proposition_3_4_183 N x p hp
  exact ⟨K, hK, fun t i => ht t _ id (HasCoordinateLaws.pi _) i⟩

/-- Equation (183), arbitrary mixed schedule, actual independent endpoint law. -/
theorem Discrete.proposition_3_4_183_paper (E : Discrete) (N : ℕ) (x : Fin N → ℕ)
    (p : ℝ) (hp : 2 ≤ p) : ∃ K : ℝ, 0 < K ∧ ∀ (t : ℕ) (i : Fin N),
      Integrable (fun y : Fin N → ℕ => ‖iteratedDeriv 1 (E.phase t (y i)) 0‖ ^ p)
        (Measure.pi (fun j => (Mixed.endpointLaw E.toMixed 0 t (x j)).toMeasure)) ∧
      (∫ y : Fin N → ℕ, ‖iteratedDeriv 1 (E.phase t (y i)) 0‖ ^ p
        ∂Measure.pi (fun j => (Mixed.endpointLaw E.toMixed 0 t (x j)).toMeasure)) ≤ K * (1 + (t : ℝ)) ^ (p / 2) := by
  obtain ⟨K, hK, ht⟩ := E.proposition_3_4_183 N x p hp
  exact ⟨K, hK, fun t i => ht t _ id (HasCoordinateLaws.pi _) i⟩

/-- Equation (184) under the actual independent endpoint product measure. -/
theorem Spatial.proposition_3_4_184_paper (E : Spatial) (C : Cesaro E.rate) (N : ℕ)
    (p : ℝ) (hp : 2 ≤ p) : ∃ T₀ : ℝ≥0, ∀ x : Fin N → ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t ≥ T₀,
      Integrable (windowMoment (E.scales C) E.phase p t)
        (Measure.pi (fun j => PureBirth.law E.toPureBirth t (x j))) ∧
      (∫ y : Fin N → ℕ, windowMoment (E.scales C) E.phase p t y
        ∂Measure.pi (fun j => PureBirth.law E.toPureBirth t (x j))) ≤ K := by
  obtain ⟨T₀, ht⟩ := E.proposition_3_4_184 C N p hp
  refine ⟨T₀, ?_⟩
  intro x
  obtain ⟨K, hK, hbound⟩ := ht x
  exact ⟨K, hK, fun t ht => hbound t ht _ id (HasCoordinateLaws.pi _)⟩

/-- Equation (184), arbitrary mixed schedule, actual independent endpoint law. -/
theorem Discrete.proposition_3_4_184_paper (E : Discrete) (C : Cesaro E.rate) (N : ℕ)
    (p : ℝ) (hp : 2 ≤ p) : ∃ T₀ : ℕ, ∀ x : Fin N → ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t ≥ T₀,
      Integrable (windowMoment (E.scales C) E.phase p t)
        (Measure.pi (fun j => (Mixed.endpointLaw E.toMixed 0 t (x j)).toMeasure)) ∧
      (∫ y : Fin N → ℕ, windowMoment (E.scales C) E.phase p t y
        ∂Measure.pi (fun j => (Mixed.endpointLaw E.toMixed 0 t (x j)).toMeasure)) ≤ K := by
  obtain ⟨T₀, ht⟩ := E.proposition_3_4_184 C N p hp
  refine ⟨T₀, ?_⟩
  intro x
  obtain ⟨K, hK, hbound⟩ := ht x
  exact ⟨K, hK, fun t ht => hbound t ht _ id (HasCoordinateLaws.pi _)⟩

end CollisionTail
