module
public import Bernoulli.SpliceDescent
public import Bernoulli.SpliceWinding
public import Bernoulli.GeneralContours

/-! Analytic facts of the actual logarithmic phases needed for the splice. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology ContDiff NNReal
namespace CollisionTail

structure SpliceAnalyticData (E : Spatial) (Ω : Set ℂ) (f : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ f (ball 0 E.bounds.Rminus)
  circle : ∀ c : ℝ, |c| < E.bounds.shiftRadius →
    CircleDescentProperties f Ω c E.bounds.Rcircle
  circleC1 : ∀ c a : ℝ, Descent.circle c E.bounds.Rcircle a ∈ Ω →
    ContDiffAt ℝ 1 (Descent.height f (Descent.circle c E.bounds.Rcircle)) a
  contains_nonreal : ∀ w : ℂ, w.im ≠ 0 → w ∈ Ω
  contains_strip : ∀ w : ℂ, -E.bounds.U⁻¹ < w.re → w.re < E.bounds.L → w ∈ Ω

theorem Spatial.spliceAnalyticData (E : Spatial) (t : ℝ≥0) (m : ℕ) :
    SpliceAnalyticData E E.descentDomain (E.phase t m) := by
  refine ⟨E.phase_holomorphic t m, E.proposition_2_7 t m, ?_, ?_, ?_⟩
  · intro c a ha
    apply Descent.phase_real_contDiffAt
    · intro k
      exact (E.rate_pos k).ne'
    · intro k
      exact ha k
  · intro w hw k heq
    apply hw
    rw [heq]
    rfl
  · intro w _ hw k heq
    have h := congrArg Complex.re heq
    simp only [Complex.ofReal_re] at h
    linarith [E.rate_lower k]

theorem Discrete.spliceAnalyticData (E : Discrete) (t m : ℕ) :
    SpliceAnalyticData E.toSpatial E.descentDomain (E.phase t m) := by
  refine ⟨E.phase_holomorphic t m, E.proposition_2_7 t m, ?_, ?_, ?_⟩
  · intro c a ha
    apply Descent.phase_real_contDiffAt
    · intro k
      cases k with
      | inl k => exact (E.toSpatial.rate_pos k).ne'
      | inr k => exact E.temporalPole_ne_zero k
    · intro k
      cases k with
      | inl k => exact ha.1 k
      | inr k => exact ha.2 k
  · intro w hw
    constructor
    · intro k heq
      apply hw
      rw [heq]
      rfl
    · intro k heq
      apply hw
      rw [heq]
      rfl
  · intro w hlo hhi
    refine ⟨?_, ?_⟩
    · intro k heq
      have h := congrArg Complex.re heq
      simp only [Complex.ofReal_re] at h
      linarith [E.toSpatial.rate_lower k]
    · intro k heq
      have h := congrArg Complex.re heq
      simp only [Complex.ofReal_re] at h
      cases hk : E.geometric k
      · simp only [Discrete.temporalPole, hk, Bool.false_eq_true, ite_false] at h
        linarith [E.alpha_inv_lower k, E.bounds.L_lt_B₁, E.bounds.B₁_lt_B₂]
      · simp only [Discrete.temporalPole, hk, ite_true] at h
        have hi := (inv_lt_inv₀ E.bounds.U_pos (E.beta_pos k)).mpr (E.beta_upper k)
        linarith

end CollisionTail
