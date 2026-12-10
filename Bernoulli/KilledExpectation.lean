module
public import Bernoulli.KarlinMcGregorModel
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Integration of the independently killed endpoint weights. The bounded
density is defined from actual path weights, and its atom masses are proved. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Complex Set Filter
open scoped Topology NNReal
namespace CollisionTail.KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : KarlinMcGregorModel T)

theorem product_atom {N : ℕ} (t : T) (x y : Fin N → ℕ) :
    (M.toGaussianModel.productLaw t x).real {y} = ∏ i, M.decoupling.probability t (x i) (y i) := by
  have (i : Fin N) := M.probability t (x i)
  unfold GaussianModel.productLaw
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ => M.single_mass t (x i) (y i))

noncomputable def killedDensity {N : ℕ} (t : T) (x y : Fin N → ℕ) : ℝ :=
  M.killed t x y / (M.toGaussianModel.productLaw t x).real {y}

theorem killedDensity_bounds {N : ℕ} (t : T) (x y : Fin N → ℕ) :
    0 ≤ M.killedDensity t x y ∧ M.killedDensity t x y ≤ 1 := by
  have hdom : M.killed t x y ≤ (M.toGaussianModel.productLaw t x).real {y} := by
    rw [M.product_atom]
    exact M.killed_domination t x y
  refine ⟨div_nonneg (M.killed_nonneg t x y) measureReal_nonneg, ?_⟩
  by_cases hp : (M.toGaussianModel.productLaw t x).real {y} = 0
  · simp only [killedDensity, hp, div_zero, zero_le_one]
  · exact (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hp))).mpr hdom

theorem killedDensity_mass {N : ℕ} (t : T) (x y : Fin N → ℕ) :
    (M.toGaussianModel.productLaw t x).real {y} * M.killedDensity t x y = M.killed t x y := by
  have hdom := M.killed_domination t x y
  rw [← M.product_atom t x y] at hdom
  by_cases hp : (M.toGaussianModel.productLaw t x).real {y} = 0
  · have hk : M.killed t x y = 0 := le_antisymm (hp ▸ hdom) (M.killed_nonneg t x y)
    simp only [hp, hk, zero_mul]
  · unfold killedDensity
    field_simp

noncomputable def killedObservable {N : ℕ} (t : T) (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (y : Fin N → ℕ) : ℂ :=
  (M.killedDensity t x y : ℂ) * (F (stationaryVector M.scales M.family.phase t y) : ℂ)

theorem killedObservable_bound {N : ℕ} (t : T) (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (_hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B)
    (y : Fin N → ℕ) : ‖M.killedObservable t x F y‖ ≤ B := by
  have hd := M.killedDensity_bounds t x y
  rw [killedObservable, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.1,
    Complex.norm_real]
  exact (mul_le_mul hd.2 (hF _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)

theorem killedObservable_integrable {N : ℕ} (t : T) (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) :
    Integrable (M.killedObservable t x F) (M.toGaussianModel.productLaw t x) :=
  (integrable_const B).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall (M.killedObservable_bound t x F B hB hF))

noncomputable def killedExpectation {N : ℕ} (t : T) (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) : ℂ :=
  ∫ y, M.killedObservable t x F y ∂M.toGaussianModel.productLaw t x

/-- The expectation is exactly the sum of the independently killed path
weights times F of the stationary coordinates. -/
theorem killedExpectation_eq_sum {N : ℕ} (t : T) (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) :
    M.killedExpectation t x F = ∑' y : Fin N → ℕ,
      (M.killed t x y : ℂ) * (F (stationaryVector M.scales M.family.phase t y) : ℂ) := by
  unfold killedExpectation
  rw [integral_countable (M.killedObservable_integrable t x F B hB hF)]
  apply tsum_congr
  intro y
  rw [killedObservable, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, M.killedDensity_mass]

end CollisionTail.KarlinMcGregorModel
