module
public import Bernoulli.SurvivalIntegralAsymptotics
public import Bernoulli.GaussianCollisionTwo

/-! The literal collision-tail bound in Theorem 1.13 for N ≤ 2.
The arbitrary-dimensional normalization is proved by
`CollisionTail.gaussianCollisionConstant_eq_collisionConstant` in GaussianVandermondeNormalization.lean. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous
open scoped NNReal
namespace CollisionTail

theorem Spatial.theorem_1_13_of_le_two (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (hN : N ≤ 2) (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < (E.scales C).sigma t ∧
      |PureBirth.survivalProbability E.toPureBirth t x - collisionConstant N * h E.rate x *
        (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) * (E.scales C).psiG t := by
  simpa only [gaussianCollisionConstant_eq_collisionConstant_of_le_two N hN] using
    E.collision_tail_integral C x hx

theorem Discrete.theorem_1_13_of_le_two (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (hN : N ≤ 2) (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < (E.scales C).sigma t ∧
      |Mixed.survivalProbability E.toMixed 0 t x - collisionConstant N * h E.rate x *
        (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) * (E.scales C).psiG t := by
  simpa only [gaussianCollisionConstant_eq_collisionConstant_of_le_two N hN] using
    E.collision_tail_integral C x hx

end CollisionTail
