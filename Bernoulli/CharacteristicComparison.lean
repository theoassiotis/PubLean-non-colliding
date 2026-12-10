module
public import Bernoulli.CharacteristicModel

/-! Deterministic and integral comparisons for the characteristic-function
argument. Only second moments, not exponential moments of the Taylor error,
are used on the exceptional endpoint set. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem imaginary_linear_re (u a : ℝ) : (I * (u : ℂ) * (a : ℂ)).re = 0 := by
  simp [Complex.mul_re, Complex.mul_im]

 theorem imaginary_linear_norm (u a : ℝ) : ‖I * (u : ℂ) * (a : ℂ)‖ = |u| * |a| := by
  simp [Complex.norm_real, Real.norm_eq_abs]

 theorem gaussian_exponent_comparison (z : ℂ) (u a b V h c : ℝ)
    (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hz : ‖z - (I * (u : ℂ) * (a : ℂ) + ((u ^ 2 / 2 * b : ℝ) : ℂ))‖ ≤ h)
    (hb : |b - 1| ≤ c) :
    ‖Complex.exp z - Complex.exp (I * (u : ℂ) * (V : ℂ) + ((u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      Real.exp (u ^ 2 / 2 + h + u ^ 2 / 2 * c) *
        (h + |u| * |a - V| + u ^ 2 / 2 * c) := by
  let q := I * (u : ℂ) * (a : ℂ) + ((u ^ 2 / 2 * b : ℝ) : ℂ)
  let v := I * (u : ℂ) * (V : ℂ) + ((u ^ 2 / 2 : ℝ) : ℂ)
  have hqr : q.re = u ^ 2 / 2 * b := by dsimp only [q]; rw [Complex.add_re, imaginary_linear_re, Complex.ofReal_re, zero_add]
  have hvr : v.re = u ^ 2 / 2 := by dsimp only [v]; rw [Complex.add_re, imaginary_linear_re, Complex.ofReal_re, zero_add]
  have hRe : z.re ≤ u ^ 2 / 2 + h + u ^ 2 / 2 * c := by
    have hr := ((Complex.re_le_norm (z - q)).trans hz)
    rw [Complex.sub_re, hqr] at hr
    have hm := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (show 0 ≤ u ^ 2 / 2 by positivity)
    nlinarith
  have hReV : v.re ≤ u ^ 2 / 2 + h + u ^ 2 / 2 * c := by rw [hvr]; nlinarith [mul_nonneg (show 0 ≤ u ^ 2 / 2 by positivity) hc]
  have hqv : ‖q - v‖ ≤ |u| * |a - V| + u ^ 2 / 2 * c := by
    have he : q - v = I * (u : ℂ) * ((a - V : ℝ) : ℂ) + ((u ^ 2 / 2 * (b - 1) : ℝ) : ℂ) := by
      dsimp [q, v]; push_cast; ring
    rw [he]
    have hnorm := norm_add_le (I * (u : ℂ) * ((a - V : ℝ) : ℂ)) ((u ^ 2 / 2 * (b - 1) : ℝ) : ℂ)
    rw [imaginary_linear_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show 0 ≤ u ^ 2 / 2 by positivity)] at hnorm
    exact hnorm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity)))
  have hdist : ‖z - v‖ ≤ h + |u| * |a - V| + u ^ 2 / 2 * c := by
    have hh₁ : ‖z - v‖ ≤ ‖z - q‖ + ‖q - v‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (z - q) (q - v)
    have hh₂ := add_le_add hz hqv
    exact hh₁.trans (hh₂.trans_eq (by ring))
  exact (exp_sub_exp_le_halfplane z v _ hRe hReV).trans
    (mul_le_mul_of_nonneg_left hdist (Real.exp_pos _).le)

 theorem imaginary_terminal_norm (u σ rate : ℝ) (_hσ : 0 < σ) (_hrate : 0 < rate) :
    1 ≤ ‖1 - imaginarySpectral u σ / (rate : ℂ)‖ := by
  have hRe : (1 - imaginarySpectral u σ / (rate : ℂ)).re = 1 := by
    simp [Complex.div_re, imaginarySpectral_re]
  have hh := Complex.re_le_norm (1 - imaginarySpectral u σ / (rate : ℂ))
  rwa [hRe] at hh

 theorem imaginary_terminal_error (u σ rate : ℝ) (hσ : 0 < σ) (hrate : 0 < rate) :
    ‖(1 - imaginarySpectral u σ / (rate : ℂ))⁻¹ - 1‖ ≤ |u| / (σ * rate) := by
  let f := 1 - imaginarySpectral u σ / (rate : ℂ)
  have hn : 1 ≤ ‖f‖ := imaginary_terminal_norm u σ rate hσ hrate
  have hf : f ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖f‖ ≠ 0)
  have he : f⁻¹ - 1 = (imaginarySpectral u σ / (rate : ℂ)) / f := by
    have he₁ : imaginarySpectral u σ / (rate : ℂ) = 1 - f := by dsimp [f]; ring
    rw [he₁]
    field_simp
  rw [he, norm_div]
  calc
    _ ≤ ‖imaginarySpectral u σ / (rate : ℂ)‖ := div_le_self (norm_nonneg _) hn
    _ = _ := by rw [norm_div, imaginarySpectral_norm u σ hσ, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hrate]; ring

/-- A Young-inequality estimate on an arbitrary exceptional set. -/
 theorem exceptional_integral_bound (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (Z : ℕ → ℂ) (A : Set ℕ) (ε : ℝ) (hε : 0 < ε)
    (hZ : Integrable (fun m => ‖Z m‖ ^ 2) μ) :
    Integrable (A.indicator (fun m => ‖Z m‖)) μ ∧
      (∫ m, A.indicator (fun m => ‖Z m‖) m ∂μ) ≤
        ε * (∫ m, ‖Z m‖ ^ 2 ∂μ) + μ.real A / ε := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hiOne : Integrable (A.indicator (fun _ : ℕ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hA
  have hiB : Integrable (fun m => ε * ‖Z m‖ ^ 2 + ε⁻¹ * A.indicator (fun _ : ℕ => (1 : ℝ)) m) μ := by
    convert! (hZ.const_mul ε).add (hiOne.const_mul ε⁻¹) using 1
  have hb (m : ℕ) : A.indicator (fun m => ‖Z m‖) m ≤
      ε * ‖Z m‖ ^ 2 + ε⁻¹ * A.indicator (fun _ : ℕ => (1 : ℝ)) m := by
    by_cases hm : m ∈ A
    · simp only [Set.indicator_of_mem hm]
      have hh := sq_nonneg (ε * ‖Z m‖ - 1)
      have hi := inv_mul_cancel₀ hε.ne'
      have hh₂ := mul_nonneg hε.le (norm_nonneg (Z m))
      nlinarith
    · simp only [Set.indicator_of_notMem hm, mul_zero, add_zero]
      positivity
  have hi : Integrable (A.indicator (fun m => ‖Z m‖)) μ :=
    hiB.mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall (fun m => by
      have hn : 0 ≤ A.indicator (fun m => ‖Z m‖) m := Set.indicator_nonneg (fun m _ => norm_nonneg _) _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb m))
  refine ⟨hi, (integral_mono hi hiB hb).trans_eq ?_⟩
  rw [integral_add (hZ.const_mul ε) (hiOne.const_mul ε⁻¹), integral_const_mul,
    integral_const_mul, integral_indicator_const 1 hA, smul_eq_mul, mul_one]
  ring

end CollisionTail
