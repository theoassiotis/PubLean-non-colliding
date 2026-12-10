module
public import Bernoulli.GaussianVandermondeNormalization
public import Bernoulli.SurvivalIntegralAsymptotics

/-! The full collision-tail theorem, with the independently evaluated
Gamma-product coefficient, under (A1) and (A2). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous
open scoped NNReal
namespace CollisionTail

theorem gaussian_vandermonde_integral (N : ℕ) :
    (2 * Real.pi) ^ (-(N : ℝ) / 2) *
      (∫ u in realChamber N, vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)) = collisionConstant N := by
  simpa only [gaussianCollisionConstant, gaussianChamberExpectationReal, one_mul] using
    gaussianCollisionConstant_eq_collisionConstant N

theorem Spatial.theorem_1_13 (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < (E.scales C).sigma t ∧
      |PureBirth.survivalProbability E.toPureBirth t x - collisionConstant N * h E.rate x *
        (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) * (E.scales C).psiG t := by
  simpa only [gaussianCollisionConstant_eq_collisionConstant] using E.collision_tail_integral C x hx

theorem Discrete.theorem_1_13 (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < (E.scales C).sigma t ∧
      |Mixed.survivalProbability E.toMixed 0 t x - collisionConstant N * h E.rate x *
        (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) * (E.scales C).psiG t := by
  simpa only [gaussianCollisionConstant_eq_collisionConstant] using E.collision_tail_integral C x hx

/-- Theorem 1.13 as stated in the pinned paper, continuous time. -/
theorem Spatial.theorem_1_13_paper (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |PureBirth.survivalProbability E.toPureBirth t x - collisionConstant N * h E.rate x *
        (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) * (E.scales C).psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := E.theorem_1_13 C x hx
  exact ⟨T₀, K, hK, fun t hT => (ht t hT).2⟩

/-- Theorem 1.13 as stated in the pinned paper, arbitrary mixed discrete schedule. -/
theorem Discrete.theorem_1_13_paper (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |Mixed.survivalProbability E.toMixed 0 t x - collisionConstant N * h E.rate x *
        (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) * (E.scales C).psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := E.theorem_1_13 C x hx
  exact ⟨T₀, K, hK, fun t hT => (ht t hT).2⟩

end CollisionTail
