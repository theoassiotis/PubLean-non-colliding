module
public import Bernoulli.CharacteristicIntegral
public import Bernoulli.GaussianRateScales

/-! The test-function class and quantitative conclusion of Proposition 3.5.
The conclusion is proved for both concrete regimes in Proposition35.lean. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

/-- The test-function hypotheses of Proposition 3.5, with a single constant
for the polynomial growth and the Lipschitz estimate on every ball. -/
structure GaussianTest {N : ℕ} (H : EuclideanSpace ℝ (Fin N) → ℂ) where
  continuous : Continuous H
  C : ℝ
  C_pos : 0 < C
  q : ℝ
  q_nonneg : 0 ≤ q
  growth : ∀ v, ‖H v‖ ≤ C * (1 + ‖v‖ ^ q)
  local_lipschitz : ∀ R : ℝ, 1 ≤ R → ∀ v w, max ‖v‖ ‖w‖ ≤ R →
    ‖H v - H w‖ ≤ C * (1 + R ^ q) * ‖v - w‖

noncomputable def gaussianExpectation {N : ℕ} (H : EuclideanSpace ℝ (Fin N) → ℂ) : ℂ :=
  (((2 * Real.pi) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
    ∫ v : EuclideanSpace ℝ (Fin N), H v * ((Real.exp (-‖v‖ ^ 2 / 2) : ℝ) : ℂ)

noncomputable def windowObservable {T : Type} [Preorder T] {N : ℕ} (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) (H : EuclideanSpace ℝ (Fin N) → ℂ)
    (t : T) (y : Fin N → ℕ) : ℂ := by
  classical
  exact if ∀ i, S.inWindow t (y i) then H (stationaryVector S phase t y) else 0

/-- Equations (189)--(190), under the actual independent endpoint laws.
The concrete regime theorems establishing this conclusion are in Proposition35.lean. -/
def QuantitativeGaussianLimit {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : CharacteristicModel T) {N : ℕ} (x : Fin N → ℕ)
    (H : EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∃ T₀ : T, ∃ C : ℝ, 0 < C ∧ ∀ t > T₀,
    0 < M.scales.gamma t ∧ M.scales.gamma t < 1 ∧
    Integrable (windowObservable M.scales M.family.phase H t)
      (Measure.pi (fun i => M.law t (x i))) ∧
    ‖(∫ y : Fin N → ℕ, windowObservable M.scales M.family.phase H t y
      ∂Measure.pi (fun i => M.law t (x i))) - gaussianExpectation H‖ ≤ C * M.scales.psiG t

end CollisionTail
