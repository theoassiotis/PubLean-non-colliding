module

public import Bernoulli.Geometric
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Kernel.Basic

/-! Probability-measure semantics for the inhomogeneous geometric one-step kernel. -/
@[expose] public section
set_option autoImplicit false

open MeasureTheory

namespace Geometric

/-- The independent one-particle law, defined directly from Definition 1.2's weights. -/
noncomputable def law (E : Environment) (t y : ℕ) : Measure ℕ :=
  Measure.sum (fun z => ENNReal.ofReal (step E t y z) • Measure.dirac z)

theorem law_isProbabilityMeasure (E : Environment) (t y : ℕ) (M : ℝ)
    (hM : ∀ x, E.rate x ≤ M) : IsProbabilityMeasure (law E t y) := by
  exact (step_hasSum E t y M hM).isProbabilityMeasure_sum_dirac (step_nonneg E t y)

theorem law_singleton (E : Environment) (t y z : ℕ) :
    law E t y {z} = ENNReal.ofReal (step E t y z) := by
  exact Measure.sum_smul_dirac_singleton

/-- Integrability of the generally unbounded characteristic polynomial is proved
from absolute convergence; it is not assumed in the expectation identity. -/
theorem rho_integrable (E : Environment) (t y : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ x, L ≤ E.rate x) (hM : ∀ x, E.rate x ≤ M)
    (hbeta : E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    Integrable (fun z => Inhomogeneous.rho E.rate z w) (law E t y) := by
  apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  have h := step_eigenfunction_summable_norm E t y w L M U hU hL hM hbeta hw
  simpa only [ENNReal.toReal_ofReal (step_nonneg E t y _), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (step_nonneg E t y _)] using h

/-- Proposition 3.1's geometric one-step identity as a genuine complex expectation. -/
theorem one_step_expectation (E : Environment) (t y : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ x, L ≤ E.rate x) (hM : ∀ x, E.rate x ≤ M)
    (hbeta : E.beta t ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    (∫ z, Inhomogeneous.rho E.rate z w ∂law E t y) =
      Inhomogeneous.rho E.rate y w / (1 + (E.beta t : ℂ) * w) := by
  rw [integral_countable (rho_integrable E t y w L M U hU hL hM hbeta hw)]
  simp only [measureReal_def, law_singleton,
    ENNReal.toReal_ofReal (step_nonneg E t y _), Complex.real_smul]
  exact (step_eigenfunction_hasSum E t y w L M U hU hL hM hbeta hw).tsum_eq

/-- The measure-valued one-step kernel, measurable because the state space is discrete. -/
noncomputable def kernel (E : Environment) (t : ℕ) : ProbabilityTheory.Kernel ℕ ℕ where
  toFun := law E t
  measurable' := measurable_of_countable _

/-- Bounded positive spatial rates make this a Markov kernel at every absolute time. -/
theorem kernel_isMarkov (E : Environment) (t : ℕ) (M : ℝ)
    (hM : ∀ x, E.rate x ≤ M) : ProbabilityTheory.IsMarkovKernel (kernel E t) :=
  ⟨fun y => law_isProbabilityMeasure E t y M hM⟩

@[simp] theorem kernel_singleton (E : Environment) (t y z : ℕ) :
    kernel E t y {z} = ENNReal.ofReal (step E t y z) :=
  law_singleton E t y z

end Geometric
