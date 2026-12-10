module

public import Bernoulli.ContinuousTime
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The exact structural assumptions (A1) and (A2) of arXiv:2606.27261v1.
The Cesàro hypothesis concerns reciprocal rates, not pointwise convergence. -/
@[expose] public section
set_option autoImplicit false

open Filter
open scoped Topology NNReal

namespace CollisionTail

structure Bounds where
  L : ℝ
  B₁ : ℝ
  B₂ : ℝ
  U : ℝ
  L_pos : 0 < L
  L_lt_B₁ : L < B₁
  B₁_lt_B₂ : B₁ < B₂
  B₂_lt_U : B₂ < U

theorem Bounds.B₁_pos (b : Bounds) : 0 < b.B₁ := b.L_pos.trans b.L_lt_B₁
theorem Bounds.B₂_pos (b : Bounds) : 0 < b.B₂ := b.B₁_pos.trans b.B₁_lt_B₂
theorem Bounds.U_pos (b : Bounds) : 0 < b.U := b.B₂_pos.trans b.B₂_lt_U

/-- Spatial part of (A1), common to the two time regimes. -/
structure Spatial where
  bounds : Bounds
  rate : ℕ → ℝ
  rate_lower : ∀ n, bounds.L < rate n
  rate_upper : ∀ n, rate n < bounds.B₁

theorem Spatial.rate_pos (E : Spatial) (n : ℕ) : 0 < E.rate n :=
  E.bounds.L_pos.trans (E.rate_lower n)

/-- The average in (A2), with its inclusive upper index. -/
noncomputable def reciprocalAverage (rate : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), (rate k)⁻¹) / (n + 1 : ℕ)

structure Cesaro (rate : ℕ → ℝ) where
  Λ : ℝ
  Λ_pos : 0 < Λ
  limit : Tendsto (reciprocalAverage rate) atTop (𝓝 Λ)

/-- The temporal part of (A1). The Boolean update schedule remains arbitrary. -/
structure Discrete extends Spatial where
  alpha : ℕ → ℝ
  beta : ℕ → ℝ
  geometric : ℕ → Bool
  alpha_inv_lower : ∀ t, bounds.B₂ < (alpha t)⁻¹
  alpha_inv_upper : ∀ t, (alpha t)⁻¹ < bounds.U
  beta_lower : ∀ t, bounds.L < beta t
  beta_upper : ∀ t, beta t < bounds.U

theorem Discrete.alpha_pos (E : Discrete) (t : ℕ) : 0 < E.alpha t :=
  inv_pos.mp (E.bounds.B₂_pos.trans (E.alpha_inv_lower t))

theorem Discrete.beta_pos (E : Discrete) (t : ℕ) : 0 < E.beta t :=
  E.bounds.L_pos.trans (E.beta_lower t)

theorem Discrete.alpha_lower (E : Discrete) (t : ℕ) : E.bounds.U⁻¹ < E.alpha t := by
  exact (inv_lt_comm₀ E.bounds.U_pos (E.alpha_pos t)).mpr (E.alpha_inv_upper t)

theorem Discrete.alpha_upper (E : Discrete) (t : ℕ) : E.alpha t < E.bounds.B₂⁻¹ := by
  exact (lt_inv_comm₀ (E.alpha_pos t) E.bounds.B₂_pos).mpr (E.alpha_inv_lower t)

/-- The asymptotic assumptions imply the original Bernoulli admissibility. -/
theorem Discrete.admissible (E : Discrete) (x t : ℕ) : E.rate x * E.alpha t < 1 := by
  have h := mul_lt_mul_of_pos_right
    ((E.rate_upper x).trans (E.bounds.B₁_lt_B₂.trans (E.alpha_inv_lower t))) (E.alpha_pos t)
  simpa only [inv_mul_cancel₀ (E.alpha_pos t).ne'] using h

noncomputable def Discrete.toMixed (E : Discrete) : Mixed.Environment where
  rate := E.rate
  rate_pos := E.toSpatial.rate_pos
  alpha := E.alpha
  alpha_nonneg := fun t => (E.alpha_pos t).le
  admissible := fun x t => (E.admissible x t).le
  beta := E.beta
  beta_nonneg := fun t => (E.beta_pos t).le
  geometric := E.geometric
  bounded_rates := ⟨E.bounds.B₁, fun x => (E.rate_upper x).le⟩

noncomputable def Spatial.toPureBirth (E : Spatial) : PureBirth.Environment where
  rate := E.rate
  rate_pos := E.rate_pos
  ceiling := E.bounds.B₁
  ceiling_pos := E.bounds.B₁_pos
  rate_le := fun x => (E.rate_upper x).le

end CollisionTail
