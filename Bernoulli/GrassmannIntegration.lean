module
public import Bernoulli.GrassmannMatrix
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi

/-! Integrable primitives for the ordered exterior-algebra integral.
All primitives are Bochner integrals; their bounds justify later Fubini steps. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Operator
namespace GaussianVandermonde

noncomputable def leftPrimitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) : E := ∫ t in Iic x, f t

section Primitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E}

omit [CompleteSpace E] in
theorem leftPrimitive_eq_interval (hf : Integrable f) (x : ℝ) :
    leftPrimitive f x = leftPrimitive f 0 + ∫ t in (0 : ℝ)..x, f t := by
  rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  unfold leftPrimitive
  abel

theorem hasDerivAt_leftPrimitive (hf : Integrable f) (hc : Continuous f) (x : ℝ) :
    HasDerivAt (leftPrimitive f) (f x) x := by
  have hd := (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x) hf.intervalIntegrable
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (leftPrimitive f 0)
  simpa only [← leftPrimitive_eq_interval hf] using hd

theorem continuous_leftPrimitive (hf : Integrable f) (hc : Continuous f) :
    Continuous (leftPrimitive f) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_leftPrimitive hf hc x).continuousAt

omit [CompleteSpace E] in
theorem norm_leftPrimitive_le (hf : Integrable f) (x : ℝ) :
    ‖leftPrimitive f x‖ ≤ ∫ t, ‖f t‖ := by
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hf.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _))

omit [CompleteSpace E] in
theorem leftPrimitive_tendsto_bot : Tendsto (leftPrimitive f) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

omit [CompleteSpace E] in
theorem leftPrimitive_tendsto_top (hf : Integrable f) :
    Tendsto (leftPrimitive f) atTop (𝓝 (∫ t, f t)) :=
  (aecover_Iic (μ := volume) tendsto_id).integral_tendsto_of_countably_generated hf

end Primitive

noncomputable def creationCLM (N : ℕ) : Space N →L[ℝ] GrassmannMatrix N :=
  (creation N).toContinuousLinearMap

noncomputable def curve {N : ℕ} (f : ℝ → Space N) (x : ℝ) : GrassmannMatrix N :=
  creationCLM N (f x)

noncomputable def primitive {N : ℕ} (f : ℝ → Space N) : ℝ → GrassmannMatrix N :=
  leftPrimitive (curve f)

noncomputable def area {N : ℕ} (f : ℝ → Space N) : ℝ → GrassmannMatrix N :=
  leftPrimitive (fun t => primitive f t * curve f t)

theorem curve_integrable {N : ℕ} {f : ℝ → Space N} (hf : Integrable f) :
    Integrable (curve f) := (creationCLM N).integrable_comp hf

theorem curve_continuous {N : ℕ} {f : ℝ → Space N} (hf : Continuous f) :
    Continuous (curve f) := (creationCLM N).continuous.comp hf

theorem primitive_eq_creation {N : ℕ} {f : ℝ → Space N} (hf : Integrable f) (x : ℝ) :
    primitive f x = creation N (leftPrimitive f x) :=
  (creationCLM N).integral_comp_comm hf.integrableOn

theorem primitive_curve_integrable {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) :
    Integrable (fun t => primitive f t * curve f t) := by
  have hi := curve_integrable hf
  have hcont := continuous_leftPrimitive hi (curve_continuous hc)
  apply (hi.norm.const_mul (∫ t, ‖curve f t‖)).mono'
    (hcont.mul (curve_continuous hc)).aestronglyMeasurable
  filter_upwards with t
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_leftPrimitive_le hi t) (norm_nonneg _))

theorem primitive_hasDerivAt {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (curve f x) x :=
  hasDerivAt_leftPrimitive (curve_integrable hf) (curve_continuous hc) x

theorem area_hasDerivAt {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (x : ℝ) :
    HasDerivAt (area f) (primitive f x * curve f x) x :=
  hasDerivAt_leftPrimitive (primitive_curve_integrable hf hc)
    ((continuous_leftPrimitive (curve_integrable hf) (curve_continuous hc)).mul
      (curve_continuous hc)) x

theorem area_commutes_creation {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (x : ℝ) (v : Space N) :
    Commute (area f x) (creation N v) := by
  change leftPrimitive (fun t => primitive f t * curve f t) x * creation N v =
    creation N v * leftPrimitive (fun t => primitive f t * curve f t) x
  unfold leftPrimitive
  rw [← integral_mul_const_of_integrable (primitive_curve_integrable hf hc).integrableOn,
    ← integral_const_mul_of_integrable (primitive_curve_integrable hf hc).integrableOn]
  apply integral_congr_ae
  filter_upwards with t
  rw [primitive_eq_creation hf]
  exact (creation_product_commutes N (leftPrimitive f t) (f t) v).eq

theorem area_commutes_primitive {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (x : ℝ) :
    Commute (area f x) (primitive f x) := by
  rw [primitive_eq_creation hf]
  exact area_commutes_creation hf hc x _

theorem area_commutes_curve {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (x : ℝ) :
    Commute (area f x) (curve f x) := area_commutes_creation hf hc x _

theorem primitive_curve_primitive_zero {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (x : ℝ) :
    primitive f x * curve f x * primitive f x = 0 := by
  rw [primitive_eq_creation hf]
  have ha := creation_anticommute N (f x) (leftPrimitive f x)
  change creation N (leftPrimitive f x) * creation N (f x) * creation N (leftPrimitive f x) = 0
  rw [mul_assoc, eq_neg_of_add_eq_zero_left ha, mul_neg, ← mul_assoc, creation_square,
    zero_mul, neg_zero]

end GaussianVandermonde
