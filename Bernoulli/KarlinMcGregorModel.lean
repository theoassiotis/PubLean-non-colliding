module
public import Bernoulli.KilledDomination
public import Bernoulli.KernelDeterminantLimit
public import Bernoulli.GaussianVandermondeLimit
public import Bernoulli.Proposition36

/-! Actual endpoint laws, killed path weights, and the already checked
one-particle analytic models. No asymptotic assertion is assumed here. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Complex Metric Set Filter
open scoped Topology NNReal
namespace CollisionTail

structure KarlinMcGregorModel (T : Type) [SemilatticeSup T] [Nonempty T]
    extends GaussianModel T where
  decoupling : DecouplingModel T
  same_scales : decoupling.scales = scales
  same_phase : decoupling.phase = family.phase
  curvature : CurvatureReplacementProperties decoupling.scales decoupling.phase
  single_mass : ∀ t x y, (law t x).real {y} = decoupling.probability t x y
  killed : {N : ℕ} → T → (Fin N → ℕ) → (Fin N → ℕ) → ℝ
  killed_nonneg : ∀ {N} t (x y : Fin N → ℕ), 0 ≤ killed t x y
  killed_domination : ∀ {N} t (x y : Fin N → ℕ), killed t x y ≤ ∏ i, decoupling.probability t (x i) (y i)
  killed_determinant : ∀ {N} t (x y : Fin N → ℕ), StrictMono x → StrictMono y →
    killed t x y = (Matrix.of fun i j => decoupling.probability t (x i) (y j)).det
  killed_outside : ∀ {N} t (x y : Fin N → ℕ), ¬StrictMono y → killed t x y = 0
  ordering : ∀ᶠ t in atTop, ∀ m n, scales.inWindow t m → scales.inWindow t n →
    ((stationaryShift scales family.phase t m).re < (stationaryShift scales family.phase t n).re ↔ m < n)

noncomputable def Spatial.karlinMcGregorModel (E : Spatial) (C : Cesaro E.rate) : KarlinMcGregorModel ℝ≥0 where
  toGaussianModel := E.gaussianModel C
  decoupling := E.decouplingModel C
  same_scales := rfl
  same_phase := rfl
  curvature := E.curvatureReplacement C
  single_mass := fun _ _ _ => rfl
  killed := PureBirth.killed E.toPureBirth
  killed_nonneg := fun _ _ _ => measureReal_nonneg
  killed_domination := PureBirth.killed_le_product E.toPureBirth
  killed_determinant := PureBirth.killed_eq_det E.toPureBirth
  killed_outside := PureBirth.killed_zero_outside_chamber E.toPureBirth
  ordering := E.stationary_order_eventually C

noncomputable def Discrete.karlinMcGregorModel (E : Discrete) (C : Cesaro E.rate) : KarlinMcGregorModel ℕ where
  toGaussianModel := E.gaussianModel C
  decoupling := E.decouplingModel C
  same_scales := rfl
  same_phase := rfl
  curvature := E.curvatureReplacement C
  single_mass := by
    intro t x y
    change (Mixed.endpointLaw E.toMixed 0 t x).toMeasure.real {y} = Mixed.kernel E.toMixed 0 t x y
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      Mixed.endpointLaw_apply, ENNReal.toReal_ofReal (Mixed.kernel_nonneg E.toMixed 0 t x y)]
  killed := fun t => Mixed.killed E.toMixed 0 t
  killed_nonneg := fun t x y => Mixed.killed_nonneg E.toMixed 0 t x y
  killed_domination := fun t x y => Mixed.killed_le_product E.toMixed 0 t x y
  killed_determinant := fun t x y => Mixed.killed_eq_det E.toMixed 0 t x y
  killed_outside := fun t x y => Mixed.killed_zero_outside_chamber E.toMixed 0 t x y
  ordering := E.stationary_order_eventually C

end CollisionTail
