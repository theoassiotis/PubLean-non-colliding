module
public import Bernoulli.FreeGaussianLimit
public import Bernoulli.StationaryEventualUniqueness

/-! Theorem 1.20: eventual unique stationary points, the free Gaussian limit,
and the survival-conditioned GOE limit, in both time regimes. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Complex
open scoped NNReal
namespace CollisionTail

theorem integral_standardGaussianMeasure_real (N : ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    (∫ u, F u ∂standardGaussianMeasure N) =
      (1 / (2 * Real.pi) ^ ((N : ℝ) / 2)) * ∫ u, F u * Real.exp (-‖u‖ ^ 2 / 2) := by
  have hh := integral_standardGaussianMeasure N (fun u => (F u : ℂ))
  simp only [gaussianExpectation, ← Complex.ofReal_mul, integral_complex_ofReal] at hh
  have he := Complex.ofReal_injective hh
  rw [neg_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at he
  simpa only [one_div] using he

/-- The free quantitative Gaussian bound, using the exact paper selection. -/
theorem Spatial.theorem_1_20_free (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        ∫ u, F u ∂standardGaussianMeasure N| ≤ K * (E.scales C).psiG t :=
  (E.gaussianModel C).free_gaussian_limit_with (E.paperStationaryVector C)
    (E.paperStationaryVector_agrees C) x F B L hB hF hL

theorem Spatial.theorem_1_20_free_paper (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        (1 / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
          ∫ u, F u * Real.exp (-‖u‖ ^ 2 / 2)| ≤ K * (E.scales C).psiG t := by
  simpa only [integral_standardGaussianMeasure_real] using E.theorem_1_20_free C x F B L hB hF hL

/-- The free quantitative Gaussian bound, using the exact paper selection. -/
theorem Discrete.theorem_1_20_free (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        ∫ u, F u ∂standardGaussianMeasure N| ≤ K * (E.scales C).psiG t :=
  (E.gaussianModel C).free_gaussian_limit_with (E.paperStationaryVector C)
    (E.paperStationaryVector_agrees C) x F B L hB hF hL

theorem Discrete.theorem_1_20_free_paper (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        (1 / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
          ∫ u, F u * Real.exp (-‖u‖ ^ 2 / 2)| ≤ K * (E.scales C).psiG t := by
  simpa only [integral_standardGaussianMeasure_real] using E.theorem_1_20_free C x F B L hB hF hL

/-- All three assertions of Theorem 1.20. The endpoint integrals are under
    the independent law and its actual finite-horizon survival conditioning.
    The path assertion holds for every realization of the stated transition laws. -/
theorem Spatial.theorem_1_20_paper {Ω : Type} [MeasurableSpace Ω]
    (E : Spatial) (C : Cesaro E.rate) {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → Fin N → ℕ)
    (P : ∀ i, HasEndpointLaws μ (fun t ω => X t ω i) (fun t => PureBirth.law E.toPureBirth t (x i)))
    (J : ∀ i, HasUnitBirthTransitions E μ (fun t ω => X t ω i))
    (hmono : ∀ i, ∀ᵐ ω ∂μ, Monotone (fun t => X t ω i))
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    (μ {ω | ∃ T₀ : ℝ≥0, ∀ t ≥ T₀, ∀ i, E.uniquePaperStationaryPoint t (X t ω i)} = 1) ∧
    (∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        (1 / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
          ∫ u, F u * Real.exp (-‖u‖ ^ 2 / 2)| ≤ K * (E.scales C).psiG t) ∧
    (∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ((N.factorial : ℝ) / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
        (∏ i : Fin N, Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2)) *
        ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)| ≤
          K * (E.scales C).psiG t) :=
  ⟨probability_one_of_ae μ _ (E.theorem_1_20_ae C x μ X P J hmono),
    E.theorem_1_20_free_paper C x F B L hB hF hL,
    E.proposition_4_2_paper C x hx F B L hB hF hL⟩

/-- All three assertions of Theorem 1.20. The endpoint integrals are under
    the independent law and its actual finite-horizon survival conditioning.
    The path assertion holds for every realization of the stated transition laws. -/
theorem Discrete.theorem_1_20_paper {Ω : Type} [MeasurableSpace Ω]
    (E : Discrete) (C : Cesaro E.rate) {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Fin N → ℕ)
    (P : ∀ i, HasEndpointLaws μ (fun t ω => X t ω i)
      (fun t => (Mixed.endpointLaw E.toMixed 0 t (x i)).toMeasure))
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    (μ {ω | ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ i, E.uniquePaperStationaryPoint t (X t ω i)} = 1) ∧
    (∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        (1 / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
          ∫ u, F u * Real.exp (-‖u‖ ^ 2 / 2)| ≤ K * (E.scales C).psiG t) ∧
    (∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ((N.factorial : ℝ) / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
        (∏ i : Fin N, Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2)) *
        ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)| ≤
          K * (E.scales C).psiG t) :=
  ⟨probability_one_of_ae μ _ (E.theorem_1_20_ae C x μ X P),
    E.theorem_1_20_free_paper C x F B L hB hF hL,
    E.proposition_4_2_paper C x hx F B L hB hF hL⟩

end CollisionTail
