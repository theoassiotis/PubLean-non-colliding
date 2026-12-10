module

public import Bernoulli.MixedEigenfunctionRows
public import Bernoulli.MixedEndpointProbability
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Proposition 3.1, equation (146), for arbitrary finite Bernoulli/geometric mixtures. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

open MeasureTheory

namespace Mixed

/-- Absolute convergence of the unbounded observable over complete mixed histories. -/
theorem rho_history_summable_norm (E : Environment) (r n x : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ z, L ≤ E.rate z) (hM : ∀ z, E.rate z ≤ M)
    (hbeta : ∀ t, E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    Summable (fun p : Bernoulli.History ℕ n =>
      ‖WeightedPaths.observable (step E) (fun z => Inhomogeneous.rho E.rate z w) r x p‖) := by
  choose C hC hrows using fun t => exists_row_norm_bound E t w L M U hU hL hM (hbeta t) hw
  exact (WeightedPaths.observable_summable_bound (step E) (fun z => Inhomogeneous.rho E.rate z w)
    C hC (fun t z => (hrows t z).1) (fun t z => (hrows t z).2) r n x).1

/-- Iteration with the precise absolute-time product from equation (146). -/
theorem rho_history_hasSum (E : Environment) (r n x : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ z, L ≤ E.rate z) (hM : ∀ z, E.rate z ≤ M)
    (hbeta : ∀ t, E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    HasSum (fun p : Bernoulli.History ℕ n =>
      WeightedPaths.observable (step E) (fun z => Inhomogeneous.rho E.rate z w) r x p)
      (Inhomogeneous.rho E.rate x w * ∏ k ∈ Finset.range n, multiplier E (r + k) w) := by
  choose C hC hrows using fun t => exists_row_norm_bound E t w L M U hU hL hM (hbeta t) hw
  exact WeightedPaths.observable_hasSum (step E) (fun z => Inhomogeneous.rho E.rate z w)
    (fun t => multiplier E t w) C hC (fun t z => (hrows t z).1) (fun t z => (hrows t z).2)
    (fun t z => row_eigenfunction E t z w L M U hU hL hM (hbeta t) hw) r n x

/-- The absolute endpoint moment is finite. This uses the same kernel as Lemma 3.8. -/
theorem rho_kernel_moment_summable (E : Environment) (r n x : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ z, L ≤ E.rate z) (hM : ∀ z, E.rate z ≤ M)
    (hbeta : ∀ t, E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    Summable (fun y => kernel E r n x y * ‖Inhomogeneous.rho E.rate y w‖) := by
  have h := (rho_history_summable_norm E r n x w L M U hU hL hM hbeta hw).hasSum.tsum_fiberwise
    (WeightedPaths.endpoint id x)
  have hfiber (y : ℕ) := WeightedPaths.observable_norm_fiber (step E) (step_nonneg E)
    (fun z => Inhomogeneous.rho E.rate z w) r n x y
  simpa only [hfiber, kernel] using h.summable

/-- Grouping by endpoint identifies the path expectation with the transition-kernel series. -/
theorem rho_kernel_hasSum (E : Environment) (r n x : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ z, L ≤ E.rate z) (hM : ∀ z, E.rate z ≤ M)
    (hbeta : ∀ t, E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    HasSum (fun y => (kernel E r n x y : ℂ) * Inhomogeneous.rho E.rate y w)
      (Inhomogeneous.rho E.rate x w * ∏ k ∈ Finset.range n, multiplier E (r + k) w) := by
  have h := (rho_history_hasSum E r n x w L M U hU hL hM hbeta hw).tsum_fiberwise
    (WeightedPaths.endpoint id x)
  have hfiber (y : ℕ) := WeightedPaths.observable_fiber (step E)
    (fun z => Inhomogeneous.rho E.rate z w) r n x y
  simpa only [hfiber, kernel] using h

/-- Integrability under the actual endpoint distribution, proved rather than assumed. -/
theorem rho_integrable (E : Environment) (r n x : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ z, L ≤ E.rate z) (hM : ∀ z, E.rate z ≤ M)
    (hbeta : ∀ t, E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    Integrable (fun y => Inhomogeneous.rho E.rate y w) (endpointLaw E r n x).toMeasure := by
  rw [endpointLaw_measure_eq]
  apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal (kernel_nonneg E r n x _)] using
    rho_kernel_moment_summable E r n x w L M U hU hL hM hbeta hw

/-- The mixed eigenfunction identity as a genuine complex expectation, at arbitrary start time. -/
theorem expectation_rho (E : Environment) (r n x : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ z, L ≤ E.rate z) (hM : ∀ z, E.rate z ≤ M)
    (hbeta : ∀ t, E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    (∫ y, Inhomogeneous.rho E.rate y w ∂(endpointLaw E r n x).toMeasure) =
      Inhomogeneous.rho E.rate x w * ∏ k ∈ Finset.range n, multiplier E (r + k) w := by
  rw [PMF.integral_eq_tsum _ _ (rho_integrable E r n x w L M U hU hL hM hbeta hw)]
  simp only [endpointLaw_apply, ENNReal.toReal_ofReal (kernel_nonneg E r n x _), Complex.real_smul]
  exact (rho_kernel_hasSum E r n x w L M U hU hL hM hbeta hw).tsum_eq

/-- Proposition 3.1 in the full mixed discrete-time regime, including s = 0. -/
theorem proposition_3_1 (E : Environment) (s x : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ z, L ≤ E.rate z) (hM : ∀ z, E.rate z ≤ M)
    (hbeta : ∀ t, E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    (∫ y, Inhomogeneous.rho E.rate y w ∂(endpointLaw E 0 s x).toMeasure) =
      Inhomogeneous.rho E.rate x w * ∏ t ∈ Finset.range s, multiplier E t w := by
  simpa only [Nat.zero_add] using expectation_rho E 0 s x w L M U hU hL hM hbeta hw

/-- The source's update variable, with values in {0,1}. -/
def tau (E : Environment) (t : ℕ) : ℕ := if E.geometric t then 1 else 0

theorem multiplier_paper (E : Environment) (t : ℕ) (w : ℂ) :
    multiplier E t w = (1 - (E.alpha t : ℂ) * w) ^ (1 - tau E t) /
      (1 + (E.beta t : ℂ) * w) ^ tau E t := by
  cases h : E.geometric t <;> simp [multiplier, tau, h, one_div]

/-- Equation (146) with exactly the paper's two ordinary powers. -/
theorem proposition_3_1_paper (E : Environment) (s x : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ z, L ≤ E.rate z) (hM : ∀ z, E.rate z ≤ M)
    (hbeta : ∀ t, E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    (∫ y, Inhomogeneous.rho E.rate y w ∂(endpointLaw E 0 s x).toMeasure) =
      Inhomogeneous.rho E.rate x w * ∏ t ∈ Finset.range s,
        (1 - (E.alpha t : ℂ) * w) ^ (1 - tau E t) /
          (1 + (E.beta t : ℂ) * w) ^ tau E t := by
  simpa only [multiplier_paper] using proposition_3_1 E s x w L M U hU hL hM hbeta hw

end Mixed
