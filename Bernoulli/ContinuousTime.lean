module

public import Bernoulli.MixedEigenfunction
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Uniformization of bounded-rate pure-birth dynamics (Definition 1.1).
The auxiliary discrete chain is the already verified Bernoulli chain.
No lower bound on the positive spatial rates is required. -/
@[expose] public section
set_option autoImplicit false

open MeasureTheory
open scoped NNReal

namespace PureBirth

structure Environment where
  rate : ℕ → ℝ
  rate_pos : ∀ x, 0 < rate x
  ceiling : ℝ
  ceiling_pos : 0 < ceiling
  rate_le : ∀ x, rate x ≤ ceiling

noncomputable def clockRate (E : Environment) : ℝ≥0 := ⟨E.ceiling, E.ceiling_pos.le⟩

/-- The Bernoulli chain sampled at potential jump epochs of rate `ceiling`. -/
noncomputable def discrete (E : Environment) : Mixed.Environment where
  rate := E.rate
  rate_pos := E.rate_pos
  alpha := fun _ => E.ceiling⁻¹
  alpha_nonneg := fun _ => inv_nonneg.mpr E.ceiling_pos.le
  admissible := fun x _ => (mul_inv_le_iff₀ E.ceiling_pos).mpr (by simpa using E.rate_le x)
  beta := fun _ => 0
  beta_nonneg := fun _ => le_rfl
  geometric := fun _ => false
  bounded_rates := ⟨E.ceiling, E.rate_le⟩

/-- The generator in Definition 1.1, also evaluated on complex observables. -/
noncomputable def generator (E : Environment) (f : ℕ → ℂ) (x : ℕ) : ℂ :=
  (E.rate x : ℂ) * (f (x + 1) - f x)

theorem generator_rho (E : Environment) (x : ℕ) (w : ℂ) :
    generator E (fun y => Inhomogeneous.rho E.rate y w) x =
      -w * Inhomogeneous.rho E.rate x w := by
  rw [generator, Inhomogeneous.rho_succ]
  have h : (E.rate x : ℂ) ≠ 0 := by exact_mod_cast (E.rate_pos x).ne'
  field_simp
  ring

private theorem growth_const (c : ℝ) (r n : ℕ) :
    WeightedPaths.growth (fun _ => c) r n = c ^ n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp [WeightedPaths.growth, ih, pow_succ]

/-- A uniform absolute moment estimate for the embedded Bernoulli chain. -/
theorem discrete_history_bound (E : Environment) (n x : ℕ) (w : ℂ) :
    Summable (fun p : Bernoulli.History ℕ n =>
      ‖WeightedPaths.observable (Mixed.step (discrete E))
        (fun y => Inhomogeneous.rho E.rate y w) 0 x p‖) ∧
    (∑' p : Bernoulli.History ℕ n,
      ‖WeightedPaths.observable (Mixed.step (discrete E))
        (fun y => Inhomogeneous.rho E.rate y w) 0 x p‖) ≤
      (1 + E.ceiling⁻¹ * ‖w‖) ^ n * ‖Inhomogeneous.rho E.rate x w‖ := by
  have hc := E.ceiling_pos
  have h := WeightedPaths.observable_summable_bound (Mixed.step (discrete E))
    (fun y => Inhomogeneous.rho E.rate y w) (fun _ => 1 + E.ceiling⁻¹ * ‖w‖)
    (fun _ => by positivity)
    (fun r z => by
      simpa [Mixed.step, discrete] using
        (Mixed.bernoulli_rho_norm_hasSum (discrete E).toEnvironment r z w).summable)
    (fun r z => by
      simpa [Mixed.step, discrete] using
        Mixed.bernoulli_rho_norm_bound (discrete E).toEnvironment r z w) 0 n x
  simpa only [growth_const] using h

/-- Exact discrete eigenfunction series, with no restriction on `w`. -/
theorem discrete_rho_hasSum (E : Environment) (n x : ℕ) (w : ℂ) :
    HasSum (fun y => (Mixed.kernel (discrete E) 0 n x y : ℂ) *
      Inhomogeneous.rho E.rate y w)
      (Inhomogeneous.rho E.rate x w * (1 - (E.ceiling⁻¹ : ℂ) * w) ^ n) := by
  have hc := E.ceiling_pos
  have h := WeightedPaths.observable_hasSum (Mixed.step (discrete E))
    (fun y => Inhomogeneous.rho E.rate y w)
    (fun _ => 1 - (E.ceiling⁻¹ : ℂ) * w)
    (fun _ => 1 + E.ceiling⁻¹ * ‖w‖) (fun _ => by positivity)
    (fun r z => by
      simpa [Mixed.step, discrete] using
        (Mixed.bernoulli_rho_norm_hasSum (discrete E).toEnvironment r z w).summable)
    (fun r z => by
      simpa [Mixed.step, discrete] using
        Mixed.bernoulli_rho_norm_bound (discrete E).toEnvironment r z w)
    (fun r z => by
      simpa [Mixed.step, discrete] using
        Mixed.bernoulli_rho_hasSum (discrete E).toEnvironment r z w) 0 n x
  have hfiber (y : ℕ) := WeightedPaths.observable_fiber (Mixed.step (discrete E))
    (fun z => Inhomogeneous.rho E.rate z w) 0 n x y
  simpa only [hfiber, Mixed.kernel, Finset.prod_const, Finset.card_range] using
    h.tsum_fiberwise (WeightedPaths.endpoint id x)

/-- The absolute endpoint moment and its uniform exponential-in-step bound. -/
theorem discrete_moment_bound (E : Environment) (n x : ℕ) (w : ℂ) :
    Summable (fun y => Mixed.kernel (discrete E) 0 n x y * ‖Inhomogeneous.rho E.rate y w‖) ∧
    (∑' y, Mixed.kernel (discrete E) 0 n x y * ‖Inhomogeneous.rho E.rate y w‖) ≤
      (1 + E.ceiling⁻¹ * ‖w‖) ^ n * ‖Inhomogeneous.rho E.rate x w‖ := by
  obtain ⟨hs, hb⟩ := discrete_history_bound E n x w
  have hfiber (y : ℕ) := WeightedPaths.observable_norm_fiber (Mixed.step (discrete E))
    (Mixed.step_nonneg (discrete E)) (fun z => Inhomogeneous.rho E.rate z w) 0 n x y
  have h := hs.hasSum.tsum_fiberwise (WeightedPaths.endpoint id x)
  simp only [hfiber] at h
  exact ⟨h.summable, h.tsum_eq.symm ▸ hb⟩

theorem discrete_rho_integrable (E : Environment) (n x : ℕ) (w : ℂ) :
    Integrable (fun y => Inhomogeneous.rho E.rate y w)
      (Mixed.endpointLaw (discrete E) 0 n x).toMeasure := by
  rw [Mixed.endpointLaw_measure_eq]
  apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal (Mixed.kernel_nonneg (discrete E) 0 n x _)] using
    (discrete_moment_bound E n x w).1

theorem discrete_expectation_rho (E : Environment) (n x : ℕ) (w : ℂ) :
    (∫ y, Inhomogeneous.rho E.rate y w
      ∂(Mixed.endpointLaw (discrete E) 0 n x).toMeasure) =
      Inhomogeneous.rho E.rate x w * (1 - (E.ceiling⁻¹ : ℂ) * w) ^ n := by
  rw [PMF.integral_eq_tsum _ _ (discrete_rho_integrable E n x w)]
  simp only [Mixed.endpointLaw_apply,
    ENNReal.toReal_ofReal (Mixed.kernel_nonneg (discrete E) 0 n x _), Complex.real_smul]
  exact (discrete_rho_hasSum E n x w).tsum_eq

/-- Probability of `n` potential jump epochs in a Poisson clock. -/
noncomputable def poissonWeight (a : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(a : ℝ)) * (a : ℝ) ^ n / (n.factorial : ℝ)

theorem poissonWeight_nonneg (a : ℝ≥0) (n : ℕ) : 0 ≤ poissonWeight a n := by
  unfold poissonWeight
  positivity

theorem poissonWeight_hasSum (a : ℝ≥0) : HasSum (poissonWeight a) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure a

/-- The Poisson probability generating function, including complex arguments. -/
theorem poisson_power_hasSum (a : ℝ≥0) (z : ℂ) :
    HasSum (fun n => (poissonWeight a n : ℂ) * z ^ n)
      (Complex.exp ((a : ℂ) * (z - 1))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((a : ℂ) * z)).mul_left
    (Complex.exp (-(a : ℂ))) using 1
  · ext n
    simp only [poissonWeight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
    ring
  · rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
    congr 1
    ring

theorem poisson_power_summable (a : ℝ≥0) (c : ℝ) :
    Summable (fun n => poissonWeight a n * c ^ n) := by
  convert (NormedSpace.expSeries_div_summable ((a : ℝ) * c)).mul_left
    (Real.exp (-(a : ℝ))) using 1
  ext n
  simp only [poissonWeight, mul_pow]
  ring

/-- Endpoint law obtained from a finite Poisson number of Bernoulli updates.
The finite potential-jump count makes this construction non-explosive. -/
noncomputable def law (E : Environment) (t : ℝ≥0) (x : ℕ) : Measure ℕ :=
  Measure.sum fun n => ENNReal.ofReal (poissonWeight (clockRate E * t) n) •
    (Mixed.endpointLaw (discrete E) 0 n x).toMeasure

instance law_isProbabilityMeasure (E : Environment) (t : ℝ≥0) (x : ℕ) :
    IsProbabilityMeasure (law E t x) := by
  constructor
  rw [law, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (poissonWeight_nonneg _)
    (poissonWeight_hasSum _).summable, (poissonWeight_hasSum _).tsum_eq,
    ENNReal.ofReal_one]

/-- Real-valued transition probabilities of the uniformized process. -/
noncomputable def kernel (E : Environment) (t : ℝ≥0) (x y : ℕ) : ℝ :=
  (law E t x).real {y}

/-- The transition probabilities are exactly the convergent Poisson mixture
of the previously verified single-particle kernels. -/
theorem kernel_hasSum (E : Environment) (t : ℝ≥0) (x y : ℕ) :
    HasSum (fun n => poissonWeight (clockRate E * t) n *
      Mixed.kernel (discrete E) 0 n x y) (kernel E t x y) := by
  have he : (∑' n, ENNReal.ofReal (poissonWeight (clockRate E * t) n) *
      ENNReal.ofReal (Mixed.kernel (discrete E) 0 n x y)) = law E t x {y} := by
    simp only [law, Measure.sum_apply _ (measurableSet_singleton y), smul_apply,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      Mixed.endpointLaw_apply, smul_eq_mul]
  have hsum : (∑' n, ENNReal.ofReal (poissonWeight (clockRate E * t) n) *
      ENNReal.ofReal (Mixed.kernel (discrete E) 0 n x y)) ≠ ⊤ := by
    rw [he]
    exact measure_ne_top _ _
  have h := ENNReal.hasSum_toReal hsum
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hsum), he] at h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (poissonWeight_nonneg _ _),
    ENNReal.toReal_ofReal (Mixed.kernel_nonneg (discrete E) 0 _ x y),
    kernel, measureReal_def] using h

@[simp] theorem poissonWeight_zero (n : ℕ) :
    poissonWeight 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [poissonWeight]

/-- The zero-duration transition includes every initial state. -/
@[simp] theorem kernel_zero (E : Environment) (x y : ℕ) :
    kernel E 0 x y = if x = y then 1 else 0 := by
  rw [← (kernel_hasSum E 0 x y).tsum_eq]
  simp [poissonWeight_zero, Mixed.kernel_zero]

@[simp] theorem law_zero (E : Environment) (x : ℕ) : law E 0 x = Measure.dirac x := by
  apply Measure.ext_of_singleton
  intro y
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change kernel E 0 x y = (Measure.dirac x {y}).toReal
  by_cases h : x = y <;> simp [h]

theorem discrete_integral_norm_bound (E : Environment) (n x : ℕ) (w : ℂ) :
    (∫ y, ‖Inhomogeneous.rho E.rate y w‖
      ∂(Mixed.endpointLaw (discrete E) 0 n x).toMeasure) ≤
      (1 + E.ceiling⁻¹ * ‖w‖) ^ n * ‖Inhomogeneous.rho E.rate x w‖ := by
  rw [PMF.integral_eq_tsum _ _ (discrete_rho_integrable E n x w).norm]
  simp only [Mixed.endpointLaw_apply,
    ENNReal.toReal_ofReal (Mixed.kernel_nonneg (discrete E) 0 n x _), smul_eq_mul]
  exact (discrete_moment_bound E n x w).2

/-- Absolute integrability after Poisson randomization, for every complex `w`. -/
theorem rho_integrable (E : Environment) (t : ℝ≥0) (x : ℕ) (w : ℂ) :
    Integrable (fun y => Inhomogeneous.rho E.rate y w) (law E t x) := by
  let a : ℝ≥0 := clockRate E * t
  apply integrable_sum_measure
  · intro n
    exact (discrete_rho_integrable E n x w).smul_measure ENNReal.ofReal_ne_top
  · simp only [integral_smul_measure, ENNReal.toReal_ofReal (poissonWeight_nonneg _ _), smul_eq_mul]
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (poissonWeight_nonneg a n)
      (integral_nonneg (fun _ => norm_nonneg _)))
      (fun n => mul_le_mul_of_nonneg_left (discrete_integral_norm_bound E n x w)
        (poissonWeight_nonneg a n))
    simpa only [mul_assoc] using
      (poisson_power_summable a (1 + E.ceiling⁻¹ * ‖w‖)).mul_right
        ‖Inhomogeneous.rho E.rate x w‖

/-- Proposition 3.1, equation (146), continuous-time branch, for every `w : ℂ`
as stated in the paper. A uniform positive lower rate bound is unnecessary. -/
theorem proposition_3_1 (E : Environment) (t : ℝ≥0) (x : ℕ) (w : ℂ) :
    (∫ y, Inhomogeneous.rho E.rate y w ∂law E t x) =
      Inhomogeneous.rho E.rate x w * Complex.exp (-(t : ℂ) * w) := by
  rw [law, integral_sum_measure (rho_integrable E t x w)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (poissonWeight_nonneg _ _),
    discrete_expectation_rho, Complex.real_smul]
  let a : ℝ≥0 := clockRate E * t
  have h := (poisson_power_hasSum a (1 - (E.ceiling⁻¹ : ℂ) * w)).mul_left
    (Inhomogeneous.rho E.rate x w)
  have he : (a : ℂ) * (1 - (E.ceiling⁻¹ : ℂ) * w - 1) = -(t : ℂ) * w := by
    have hc : (E.ceiling : ℂ) ≠ 0 := by exact_mod_cast E.ceiling_pos.ne'
    change ((E.ceiling * (t : ℝ) : ℝ) : ℂ) *
      (1 - (E.ceiling⁻¹ : ℂ) * w - 1) = -(t : ℂ) * w
    push_cast
    field_simp
    ring
  rw [he] at h
  convert h.tsum_eq using 1
  congr 1
  ext n
  ring

end PureBirth
