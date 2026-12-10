module
public import Bernoulli.GaussianSkewMoments

/-! The skew Gaussian bilinear form, evaluated by ordinary Gaussian moments. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace GaussianVandermonde

noncomputable def scalarPair (f g : ℝ → ℝ) : ℝ := ∫ x, leftPrimitive f x * g x

theorem primitive_product_integrable {f g : ℝ → ℝ} (hf : Integrable f) (hc : Continuous f)
    (hg : Integrable g) (hd : Continuous g) : Integrable (fun x => leftPrimitive f x * g x) :=
  integrable_mul_of_bounded_left (continuous_leftPrimitive hf hc) hd hg _
    (norm_leftPrimitive_le hf)

theorem scalarPair_add_swap {f g : ℝ → ℝ} (hf : Integrable f) (hc : Continuous f)
    (hg : Integrable g) (hd : Continuous g) :
    scalarPair f g + scalarPair g f = (∫ x, f x) * (∫ x, g x) := by
  have hi : Integrable (fun x => f x * leftPrimitive g x) := by
    convert! primitive_product_integrable hg hd hf hc using 1
    funext x
    ring
  have hh := integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_leftPrimitive hf hc x) (fun x _ => hasDerivAt_leftPrimitive hg hd x)
    (primitive_product_integrable hf hc hg hd) hi
    ((leftPrimitive_tendsto_bot (f := f)).mul (leftPrimitive_tendsto_bot (f := g)))
    ((leftPrimitive_tendsto_top hf).mul (leftPrimitive_tendsto_top hg))
  have he : (∫ x, f x * leftPrimitive g x) = scalarPair g f := by
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  rw [he] at hh
  change scalarPair f g = _ at hh
  simp only [mul_zero, sub_zero] at hh
  linarith

theorem leftPrimitive_even_reflection {f : ℝ → ℝ} (hf : Integrable f) (hc : Continuous f)
    (he : ∀ x, f (-x) = f x) (x : ℝ) :
    leftPrimitive f (-x) = (∫ t, f t) - leftPrimitive f x := by
  let H := fun x : ℝ => leftPrimitive f (-x) + leftPrimitive f x
  have hd : ∀ x, HasDerivAt H 0 x := by
    intro x
    convert! (((hasDerivAt_leftPrimitive hf hc (-x)).comp x (hasDerivAt_neg x)).add
      (hasDerivAt_leftPrimitive hf hc x)) using 1
    simp [he]
  have hconst := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
  have hlim : Tendsto H atTop (𝓝 (∫ t, f t)) := by
    simpa only [H, Function.comp_def, zero_add] using!
      ((leftPrimitive_tendsto_bot (f := f)).comp tendsto_neg_atTop_atBot).add (leftPrimitive_tendsto_top hf)
  have hval : H 0 = ∫ t, f t := by
    apply tendsto_nhds_unique _ hlim
    exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => H 0) atTop (𝓝 (H 0))).congr
      (fun t => (hconst t 0).symm)
  have hh := hconst x 0
  rw [hval] at hh
  dsimp [H] at hh
  linarith

theorem scalarPair_of_even {f g : ℝ → ℝ} (hf : Integrable f) (hc : Continuous f)
    (hg : Integrable g) (hd : Continuous g) (he : ∀ x, f (-x) = f x) (he' : ∀ x, g (-x) = g x) :
    scalarPair f g = (∫ x, f x) * (∫ x, g x) / 2 := by
  have hh := Measure.integral_comp_mul_left (fun x => leftPrimitive f x * g x) (-1)
  simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hh
  simp_rw [leftPrimitive_even_reflection hf hc he, he'] at hh
  have heq : (fun x => ((∫ t, f t) - leftPrimitive f x) * g x) =
      fun x => (∫ t, f t) * g x - leftPrimitive f x * g x := by funext x; ring
  rw [heq, integral_sub (hg.const_mul _) (primitive_product_integrable hf hc hg hd), integral_const_mul] at hh
  change (∫ t, f t) * (∫ t, g t) - scalarPair f g = scalarPair f g at hh
  linarith

theorem integral_zero_of_odd (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) : (∫ x, f x) = 0 := by
  have hh := Measure.integral_comp_mul_left f (-1)
  simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hh
  simp_rw [hf, integral_neg] at hh
  linarith

theorem scalarPair_even_even (i j : ℕ) : scalarPair (evenWeight i) (evenWeight j) =
    (∫ x, evenWeight i x) * (∫ x, evenWeight j x) / 2 :=
  scalarPair_of_even (evenWeight_integrable i) (evenWeight_continuous i)
    (evenWeight_integrable j) (evenWeight_continuous j) (evenWeight_neg i) (evenWeight_neg j)

theorem scalarPair_odd_even (i j : ℕ) :
    scalarPair (oddWeight i) (evenWeight j) = -Real.Gamma ((i : ℝ) + j + 1 / 2) := by
  unfold scalarPair
  simp_rw [leftPrimitive_oddWeight, neg_mul, integral_neg]
  rw [integral_evenWeight_mul]

theorem scalarPair_even_odd (i j : ℕ) :
    scalarPair (evenWeight i) (oddWeight j) = Real.Gamma ((i : ℝ) + j + 1 / 2) := by
  have hh := scalarPair_add_swap (evenWeight_integrable i) (evenWeight_continuous i)
    (oddWeight_integrable j) (oddWeight_continuous j)
  rw [integral_oddWeight, mul_zero, scalarPair_odd_even,
    show (j : ℝ) + i + 1 / 2 = (i : ℝ) + j + 1 / 2 by ring] at hh
  linarith

theorem scalarPair_odd_odd (i j : ℕ) : scalarPair (oddWeight i) (oddWeight j) = 0 := by
  unfold scalarPair
  simp_rw [leftPrimitive_oddWeight]
  apply integral_zero_of_odd
  intro x
  rw [evenWeight_neg, oddWeight_neg]
  ring

end GaussianVandermonde
