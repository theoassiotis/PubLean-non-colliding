module
public import Bernoulli.ChamberVandermonde
public import Bernoulli.Proposition35

/-! Equation (254), the Gaussian--Vandermonde expectation in the final
step of Proposition 3.10, under the actual independent endpoint laws. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set MeasureTheory Filter
open scoped Topology NNReal
namespace CollisionTail

def realChamber (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {u | StrictMono (fun i => u i)}

theorem realChamber_measurable (N : ℕ) : MeasurableSet (realChamber N) := by
  unfold realChamber StrictMono
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_lt (show Measurable (fun u : EuclideanSpace ℝ (Fin N) => u i) by fun_prop)
    (show Measurable (fun u : EuclideanSpace ℝ (Fin N) => u j) by fun_prop)

noncomputable def gaussianChamberExpectation {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ) : ℂ :=
  (((2 * Real.pi) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
    ∫ u in realChamber N, (F u : ℂ) * (vandermonde u : ℂ) *
      ((Real.exp (-‖u‖ ^ 2 / 2) : ℝ) : ℂ)

theorem gaussianExpectation_chamber {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    gaussianExpectation (fun u => chamberVandermonde u * (F u : ℂ)) =
      gaussianChamberExpectation F := by
  unfold gaussianExpectation gaussianChamberExpectation
  congr 1
  rw [← integral_indicator (realChamber_measurable N)]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ realChamber N
  · rw [Set.indicator_of_mem hu, chamberVandermonde_eq]
    change StrictMono (fun i => u i) at hu
    rw [ite_eq_left hu]
    ring
  · rw [Set.indicator_of_notMem hu, chamberVandermonde_eq]
    change ¬StrictMono (fun i => u i) at hu
    rw [ite_eq_right hu, zero_mul, zero_mul]

/-- Equation (254) in continuous time, with the exact normalized integral
over the strict real Weyl chamber. -/
theorem Spatial.gaussian_vandermonde_limit (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (L : ℝ≥0)
    (hB : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      ‖(∫ y : Fin N → ℕ, windowObservable (E.scales C) E.phase
          (fun u => chamberVandermonde u * (F u : ℂ)) t y
          ∂Measure.pi (fun _i : Fin N => (E.characteristicModel C).law t 0)) -
        gaussianChamberExpectation F‖ ≤ K * (E.scales C).psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := E.proposition_3_5 C N (fun _ => 0)
    (fun u => chamberVandermonde u * (F u : ℂ)) (chamberVandermonde_gaussianTest F B L hB hL)
  refine ⟨T₀, K, hK, fun t hT => ?_⟩
  have hh := (ht t hT).2.2.2
  rw [gaussianExpectation_chamber] at hh
  convert! hh using 1

theorem Discrete.gaussian_vandermonde_limit (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (L : ℝ≥0)
    (hB : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      ‖(∫ y : Fin N → ℕ, windowObservable (E.scales C) E.phase
          (fun u => chamberVandermonde u * (F u : ℂ)) t y
          ∂Measure.pi (fun _i : Fin N => (E.characteristicModel C).law t 0)) -
        gaussianChamberExpectation F‖ ≤ K * (E.scales C).psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := E.proposition_3_5 C N (fun _ => 0)
    (fun u => chamberVandermonde u * (F u : ℂ)) (chamberVandermonde_gaussianTest F B L hB hL)
  refine ⟨T₀, K, hK, fun t hT => ?_⟩
  have hh := (ht t hT).2.2.2
  rw [gaussianExpectation_chamber] at hh
  convert! hh using 1

end CollisionTail
