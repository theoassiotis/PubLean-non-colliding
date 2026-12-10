module
public import Bernoulli.GaussianLocalLimit

/-! Corollary 2.13, including uniqueness of the paper's stationary selection
and the endpoint-uniform real local transition estimate (144). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

/-- The uniform exact-saddle estimate (145). -/
theorem Spatial.exact_saddle_local_limit (E : Spatial) (C : Cesaro E.rate) (x : ℕ) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀, ∀ m, (E.scales C).inWindow t m →
      ‖((PureBirth.kernel E.toPureBirth t x m) : ℂ) - rho E.rate x (saddle (E.phase t m) : ℂ) *
        (E.decouplingModel C).leading t m‖ ≤ K / (E.scales C).sigma t ^ 2 := by
  obtain ⟨_, _, he⟩ := (E.phaseFamily C).saddle_exponential_error
    (E.proposition_2_3 C) (E.proposition_2_4 C) (E.saddleProperties C) (E.mean_tendsto C) E.phase_zero
  obtain ⟨K, hK, ht⟩ := (E.decouplingModel C).exact_saddle_error x
    (he.mono fun _ ht m hm => (ht m hm).1)
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp ht
  exact ⟨T₀, K, hK, fun t ht => h₀ t ht.le⟩

/-- Corollary 2.13: constants and lower time do not depend on the terminal
    endpoint. The numerator uses the real form of the same rho polynomial. -/
theorem Spatial.corollary_2_13_paper (E : Spatial) (C : Cesaro E.rate) (x : ℕ) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀, ∀ m, (E.scales C).inWindow t m →
      E.uniquePaperStationaryPoint t m ∧
      E.paperStationaryPoint t m = (saddle (E.phase t m) : ℂ) ∧
      |PureBirth.kernel E.toPureBirth t x m -
        realRho E.rate x (E.paperStationaryPoint t m).re /
          (E.rate m * Real.sqrt (2 * Real.pi) * (E.scales C).sigma t) *
        Real.exp (-(-(E.scales C).sigma t * (E.paperStationaryPoint t m).re) ^ 2 / 2)| ≤
          K * Real.sqrt ((E.scales C).gamma t) / (E.scales C).sigma t := by
  obtain ⟨CE, hCE, he⟩ := (E.phaseFamily C).saddle_exponential_error
    (E.proposition_2_3 C) (E.proposition_2_4 C) (E.saddleProperties C) (E.mean_tendsto C) E.phase_zero
  obtain ⟨K, hK, ht⟩ := (E.decouplingModel C).local_limit x (E.curvatureReplacement C) CE hCE he
  obtain ⟨_, _, _, _, _, _, _, hcert⟩ := E.saddleProperties C
  have hlate : ∀ᶠ t in atTop, ∀ m, (E.scales C).inWindow t m →
      E.uniquePaperStationaryPoint t m ∧
      E.paperStationaryPoint t m = (saddle (E.phase t m) : ℂ) ∧
      |PureBirth.kernel E.toPureBirth t x m -
        realRho E.rate x (E.paperStationaryPoint t m).re /
          (E.rate m * Real.sqrt (2 * Real.pi) * (E.scales C).sigma t) *
        Real.exp (-(-(E.scales C).sigma t * (E.paperStationaryPoint t m).re) ^ 2 / 2)| ≤
          K * Real.sqrt ((E.scales C).gamma t) / (E.scales C).sigma t := by
    filter_upwards [ht, hcert, E.uniquePaperStationaryPoint_eventually C,
      E.paperStationaryPoint_agrees C] with t ht hcert huniq hagree m hm
    have heq : E.paperStationaryPoint t m = (saddle (E.phase t m) : ℂ) := by
      rw [hagree m hm]
      exact (hcert m hm).real
    refine ⟨huniq m hm, heq, ?_⟩
    have hb := ht m hm
    change ‖((PureBirth.kernel E.toPureBirth t x m) : ℂ) - rho E.rate x (saddle (E.phase t m) : ℂ) /
      ((E.rate m * Real.sqrt (2 * Real.pi) * (E.scales C).sigma t : ℝ) : ℂ) *
      (Real.exp (-((E.scales C).sigma t * saddle (E.phase t m)) ^ 2 / 2) : ℝ)‖ ≤
      K * Real.sqrt ((E.scales C).gamma t) / (E.scales C).sigma t at hb
    rw [rho_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hb
    simpa only [heq, Complex.ofReal_re, neg_mul, neg_sq] using hb
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp hlate
  exact ⟨T₀, K, hK, fun t ht => h₀ t ht.le⟩

/-- The uniform exact-saddle estimate (145). -/
theorem Discrete.exact_saddle_local_limit (E : Discrete) (C : Cesaro E.rate) (x : ℕ) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀, ∀ m, (E.scales C).inWindow t m →
      ‖((Mixed.kernel E.toMixed 0 t x m) : ℂ) - rho E.rate x (saddle (E.phase t m) : ℂ) *
        (E.decouplingModel C).leading t m‖ ≤ K / (E.scales C).sigma t ^ 2 := by
  obtain ⟨_, _, he⟩ := (E.phaseFamily C).saddle_exponential_error
    (E.proposition_2_3 C) (E.proposition_2_4 C) (E.saddleProperties C) E.meanSum_tendsto E.phase_zero
  obtain ⟨K, hK, ht⟩ := (E.decouplingModel C).exact_saddle_error x
    (he.mono fun _ ht m hm => (ht m hm).1)
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp ht
  exact ⟨T₀, K, hK, fun t ht => h₀ t ht.le⟩

/-- Corollary 2.13: constants and lower time do not depend on the terminal
    endpoint. The numerator uses the real form of the same rho polynomial. -/
theorem Discrete.corollary_2_13_paper (E : Discrete) (C : Cesaro E.rate) (x : ℕ) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀, ∀ m, (E.scales C).inWindow t m →
      E.uniquePaperStationaryPoint t m ∧
      E.paperStationaryPoint t m = (saddle (E.phase t m) : ℂ) ∧
      |Mixed.kernel E.toMixed 0 t x m -
        realRho E.rate x (E.paperStationaryPoint t m).re /
          (E.rate m * Real.sqrt (2 * Real.pi) * (E.scales C).sigma t) *
        Real.exp (-(-(E.scales C).sigma t * (E.paperStationaryPoint t m).re) ^ 2 / 2)| ≤
          K * Real.sqrt ((E.scales C).gamma t) / (E.scales C).sigma t := by
  obtain ⟨CE, hCE, he⟩ := (E.phaseFamily C).saddle_exponential_error
    (E.proposition_2_3 C) (E.proposition_2_4 C) (E.saddleProperties C) E.meanSum_tendsto E.phase_zero
  obtain ⟨K, hK, ht⟩ := (E.decouplingModel C).local_limit x (E.curvatureReplacement C) CE hCE he
  obtain ⟨_, _, _, _, _, _, _, hcert⟩ := E.saddleProperties C
  have hlate : ∀ᶠ t in atTop, ∀ m, (E.scales C).inWindow t m →
      E.uniquePaperStationaryPoint t m ∧
      E.paperStationaryPoint t m = (saddle (E.phase t m) : ℂ) ∧
      |Mixed.kernel E.toMixed 0 t x m -
        realRho E.rate x (E.paperStationaryPoint t m).re /
          (E.rate m * Real.sqrt (2 * Real.pi) * (E.scales C).sigma t) *
        Real.exp (-(-(E.scales C).sigma t * (E.paperStationaryPoint t m).re) ^ 2 / 2)| ≤
          K * Real.sqrt ((E.scales C).gamma t) / (E.scales C).sigma t := by
    filter_upwards [ht, hcert, E.uniquePaperStationaryPoint_eventually C,
      E.paperStationaryPoint_agrees C] with t ht hcert huniq hagree m hm
    have heq : E.paperStationaryPoint t m = (saddle (E.phase t m) : ℂ) := by
      rw [hagree m hm]
      exact (hcert m hm).real
    refine ⟨huniq m hm, heq, ?_⟩
    have hb := ht m hm
    change ‖((Mixed.kernel E.toMixed 0 t x m) : ℂ) - rho E.rate x (saddle (E.phase t m) : ℂ) /
      ((E.rate m * Real.sqrt (2 * Real.pi) * (E.scales C).sigma t : ℝ) : ℂ) *
      (Real.exp (-((E.scales C).sigma t * saddle (E.phase t m)) ^ 2 / 2) : ℝ)‖ ≤
      K * Real.sqrt ((E.scales C).gamma t) / (E.scales C).sigma t at hb
    rw [rho_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hb
    simpa only [heq, Complex.ofReal_re, neg_mul, neg_sq] using hb
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp hlate
  exact ⟨T₀, K, hK, fun t ht => h₀ t ht.le⟩

end CollisionTail
