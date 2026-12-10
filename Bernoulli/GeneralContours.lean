module

public import Bernoulli.AdmissibleContours
public import Bernoulli.CurveKernel
public import Bernoulli.CircleCurve

/-! Proposition 2.1 for actual finite piecewise C1 contours, using the standard
analytic (winding-one) formulation of positive enclosure. Simplicity is not needed. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Set Inhomogeneous
open scoped NNReal

namespace CollisionTail

/-- A positively enclosing contour in the analytic winding-index convention.
The entire spatial interval is avoided and has index one. The path is an actual
finite piecewise C1 closed curve, contained in the prescribed open half-plane.
These hypotheses also permit nonsimple curves with the same winding indices. -/
structure AdmissibleCurve (E : Spatial) where
  curve : Contour.ClosedCurve
  halfplane : ∀ w ∈ curve.trace, -E.bounds.U⁻¹ < w.re
  avoids_interval : ∀ v ∈ Icc E.bounds.L E.bounds.B₁, (v : ℂ) ∉ curve.trace
  encloses_interval : ∀ v ∈ Icc E.bounds.L E.bounds.B₁, curve.windingIndex (v : ℂ) = 1

theorem AdmissibleCurve.avoids_rate {E : Spatial} (Γ : AdmissibleCurve E) (k : ℕ) :
    (E.rate k : ℂ) ∉ Γ.curve.trace :=
  Γ.avoids_interval _ ⟨(E.rate_lower k).le, (E.rate_upper k).le⟩

theorem AdmissibleCurve.encloses_rate {E : Spatial} (Γ : AdmissibleCurve E) (k : ℕ) :
    Γ.curve.windingIndex (E.rate k : ℂ) = 1 :=
  Γ.encloses_interval _ ⟨(E.rate_lower k).le, (E.rate_upper k).le⟩

/-- Every explicit circle (16) satisfies the general contour hypotheses. -/
noncomputable def Spatial.admissibleCurve (E : Spatial) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ < 1) :
    AdmissibleCurve E where
  curve := Contour.circleCurve (E.bounds.contourCenter μ : ℂ) (E.bounds.contourRadius μ)
  halfplane := fun w hw => E.bounds.closedDisk_halfplane μ hμ1 w
    (sphere_subset_closedBall (Contour.circleCurve_trace_subset _ _
      (E.bounds.contourRadius_pos μ hμ).le hw))
  avoids_interval := by
    intro v hv hvtrace
    have hins := E.bounds.interval_inside μ hμ v hv
    have hsph := Contour.circleCurve_trace_subset _ _ (E.bounds.contourRadius_pos μ hμ).le hvtrace
    exact Set.disjoint_left.mp sphere_disjoint_ball hsph hins
  encloses_interval := fun v hv => Contour.circleCurve_windingIndex _ _ _ (E.bounds.interval_inside μ hμ v hv)

private theorem Discrete.multiplier_holomorphic (E : Discrete) (r : ℕ) :
    DifferentiableOn ℂ (Mixed.multiplier E.toMixed r) {w | -E.bounds.U⁻¹ < w.re} := by
  change DifferentiableOn ℂ (fun w => if E.geometric r then
    (1 + (E.beta r : ℂ) * w)⁻¹ else 1 - (E.alpha r : ℂ) * w) _
  cases h : E.geometric r
  · simp only [Bool.false_eq_true, ite_false]
    exact (differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)
  · simp only [ite_true]
    exact ((differentiableOn_const 1).add
      ((differentiableOn_const _).mul differentiableOn_id)).inv
        (fun w hw => E.denominator_ne_zero_of_re r w hw)

theorem Discrete.spectralProduct_holomorphic (E : Discrete) (r n : ℕ) :
    DifferentiableOn ℂ (Mixed.spectralProduct E.toMixed r n) {w | -E.bounds.U⁻¹ < w.re} :=
  DifferentiableOn.fun_finsetProd fun k _ => E.multiplier_holomorphic (r + k)

/-- The contour transform of the path-defined mixed kernel on any admissible curve. -/
theorem Discrete.contour_representation (E : Discrete) (Γ : AdmissibleCurve E.toSpatial)
    (r n x m : ℕ) :
    (Mixed.kernel E.toMixed r n x m : ℂ) =
      Γ.curve.kernel E.rate (Mixed.spectralProduct E.toMixed r n) x m := by
  let C := E.toSpatial.rateCircle (1 / 2) (by norm_num)
  have hdeform := Γ.curve.kernel_eq_circle E.rate (fun k => (E.toSpatial.rate_pos k).ne')
    C (-E.bounds.U⁻¹)
    (E.bounds.closedDisk_halfplane (1 / 2) (by norm_num)) Γ.halfplane
    Γ.avoids_rate Γ.encloses_rate _ (E.spectralProduct_holomorphic r n) x m
  rw [hdeform]
  exact Mixed.proposition_2_1 E.toMixed (E.admissibleContour (1 / 2) (by norm_num) (by norm_num)) r n x m

/-- Proposition 2.1, equations (14) and (56), discrete-time branch, on an
arbitrary admissible piecewise C1 contour. Time indices are absolute. -/
theorem Discrete.proposition_2_1_contour (E : Discrete) (Γ : AdmissibleCurve E.toSpatial)
    (r n x m : ℕ) :
    (Mixed.kernel E.toMixed r n x m : ℂ) =
      -1 / ((E.rate m : ℂ) * 2 * Real.pi * I) *
      Γ.curve.integral (fun w => rho E.rate x w *
        ((∏ k ∈ Finset.range n,
            (1 - (E.alpha (r + k) : ℂ) * w) ^ (1 - Mixed.tau E.toMixed (r + k)) /
              (1 + (E.beta (r + k) : ℂ) * w) ^ Mixed.tau E.toMixed (r + k)) /
          rho E.rate (m + 1) w)) := by
  rw [E.contour_representation Γ, Contour.ClosedCurve.kernel_paper]
  congr 2
  funext w
  simp only [Mixed.spectralProduct, Mixed.multiplier_paper]
  rfl

/-- The actual normalized mixed endpoint probability has the same representation. -/
theorem Discrete.proposition_2_1_probability (E : Discrete) (Γ : AdmissibleCurve E.toSpatial)
    (r n x m : ℕ) :
    (((Mixed.endpointLaw E.toMixed r n x).toMeasure.real {m}) : ℂ) =
      Γ.curve.kernel E.rate (Mixed.spectralProduct E.toMixed r n) x m := by
  rw [MeasureTheory.Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m), Mixed.endpointLaw_apply,
    ENNReal.toReal_ofReal (Mixed.kernel_nonneg E.toMixed r n x m)]
  exact E.contour_representation Γ r n x m

/-- The continuous-time contour transform, with no shape restriction beyond
piecewise C1 and the analytic admissibility conditions. -/
theorem Spatial.contour_representation (E : Spatial) (Γ : AdmissibleCurve E)
    (t : ℝ≥0) (x m : ℕ) :
    (PureBirth.kernel E.toPureBirth t x m : ℂ) =
      Γ.curve.kernel E.rate (fun w => Complex.exp (-(t : ℂ) * w)) x m := by
  let C := E.rateCircle (1 / 2) (by norm_num)
  have hf : DifferentiableOn ℂ (fun w => Complex.exp (-(t : ℂ) * w)) {w | -E.bounds.U⁻¹ < w.re} := by
    exact (Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn
  have hdeform := Γ.curve.kernel_eq_circle E.rate (fun k => (E.rate_pos k).ne')
    C (-E.bounds.U⁻¹)
    (E.bounds.closedDisk_halfplane (1 / 2) (by norm_num)) Γ.halfplane
    Γ.avoids_rate Γ.encloses_rate _ hf x m
  rw [hdeform]
  exact PureBirth.proposition_2_1 E.toPureBirth C t x m

/-- Proposition 2.1, equations (14) and (56), continuous-time branch, on an
arbitrary admissible piecewise C1 contour. -/
theorem Spatial.proposition_2_1_contour (E : Spatial) (Γ : AdmissibleCurve E)
    (t : ℝ≥0) (x m : ℕ) :
    (PureBirth.kernel E.toPureBirth t x m : ℂ) =
      -1 / ((E.rate m : ℂ) * 2 * Real.pi * I) *
      Γ.curve.integral (fun w => rho E.rate x w *
        (Complex.exp (-(t : ℂ) * w) / rho E.rate (m + 1) w)) := by
  rw [E.contour_representation Γ, Contour.ClosedCurve.kernel_paper]

/-- Any two admissible contours give the same mixed transition probability. -/
theorem Discrete.contour_independent (E : Discrete) (Γ Δ : AdmissibleCurve E.toSpatial)
    (r n x m : ℕ) :
    Γ.curve.kernel E.rate (Mixed.spectralProduct E.toMixed r n) x m =
      Δ.curve.kernel E.rate (Mixed.spectralProduct E.toMixed r n) x m := by
  rw [← E.contour_representation Γ, ← E.contour_representation Δ]

/-- Any two admissible contours give the same continuous transition probability. -/
theorem Spatial.contour_independent (E : Spatial) (Γ Δ : AdmissibleCurve E)
    (t : ℝ≥0) (x m : ℕ) :
    Γ.curve.kernel E.rate (fun w => Complex.exp (-(t : ℂ) * w)) x m =
      Δ.curve.kernel E.rate (fun w => Complex.exp (-(t : ℂ) * w)) x m := by
  rw [← E.contour_representation Γ, ← E.contour_representation Δ]

end CollisionTail
