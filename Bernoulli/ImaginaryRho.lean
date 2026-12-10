module
public import Bernoulli.CharacteristicWindow

/-! Global square bounds for the imaginary spectral observable, used to
control the endpoint complement in Proposition 3.5. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem imaginarySpectral_im (u σ : ℝ) : (imaginarySpectral u σ).im = -u / σ := by
  by_cases hσ : σ = 0
  · simp [imaginarySpectral, hσ]
  simp [imaginarySpectral, Complex.div_im, Complex.normSq_ofReal]
  field_simp

 theorem imaginary_terminal_sq (u σ a : ℝ) :
    ‖1 - imaginarySpectral u σ / (a : ℂ)‖ ^ 2 = 1 + (u / (σ * a)) ^ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hσ : σ = 0
  · simp [imaginarySpectral, hσ]
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.div_re, Complex.div_im,
    imaginarySpectral_re, imaginarySpectral_im]
  field_simp

 theorem rho_imaginary_sq_bound (E : Spatial) (m : ℕ) (u σ : ℝ) :
    ‖rho E.rate m (imaginarySpectral u σ)‖ ^ 2 ≤
      Real.exp ((u ^ 2 / (σ ^ 2 * E.bounds.L)) * inverseRateCoordinate E.rate m) := by
  have hfactor (k : ℕ) : ‖1 - imaginarySpectral u σ / (E.rate k : ℂ)‖ ^ 2 ≤
      Real.exp ((u ^ 2 / (σ ^ 2 * E.bounds.L)) * (E.rate k)⁻¹) := by
    rw [imaginary_terminal_sq]
    have he := Real.add_one_le_exp ((u / (σ * E.rate k)) ^ 2)
    have he₁ : 1 + (u / (σ * E.rate k)) ^ 2 ≤ Real.exp ((u / (σ * E.rate k)) ^ 2) := by
      simpa only [add_comm] using he
    apply he₁.trans
    apply Real.exp_le_exp.mpr
    have hk := E.rate_pos k
    have hi := (E.reciprocal_bounds k).2
    have hh := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hk.le)
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ u ^ 2 / σ ^ 2 by positivity)
    convert hm using 1 <;> ring
  rw [rho, norm_prod, ← Finset.prod_pow]
  have hp := Finset.prod_le_prod₀ (fun k (_ : k ∈ Finset.range m) => sq_nonneg ‖1 - imaginarySpectral u σ / (E.rate k : ℂ)‖)
    (fun k (_ : k ∈ Finset.range m) => hfactor k)
  apply hp.trans_eq
  rw [← Real.exp_sum, ← Finset.mul_sum]
  rfl

 theorem imaginary_multiplier_inverse_sq_bound (E : Discrete) (k : ℕ) (u σ : ℝ) :
    ‖(Mixed.multiplier E.toMixed k (imaginarySpectral u σ))⁻¹‖ ^ 2 ≤
      Real.exp (E.bounds.U ^ 2 * u ^ 2 / σ ^ 2) := by
  cases h : E.geometric k
  · simp only [Mixed.multiplier, Discrete.toMixed, h, Bool.false_eq_true, ite_false]
    have he : 1 - (E.alpha k : ℂ) * imaginarySpectral u σ =
        1 - imaginarySpectral u σ / ((E.alpha k)⁻¹ : ℝ) := by simp [div_eq_mul_inv, mul_comm]
    rw [he, norm_inv, inv_pow]
    have hn := imaginary_terminal_sq u σ (E.alpha k)⁻¹
    rw [hn]
    apply le_trans ((inv_le_one₀ (by positivity)).mpr (by nlinarith [sq_nonneg (u / (σ * (E.alpha k)⁻¹))]))
    exact Real.one_le_exp (by positivity)
  · simp only [Mixed.multiplier, Discrete.toMixed, h, ite_true, inv_inv]
    have he : 1 + (E.beta k : ℂ) * imaginarySpectral u σ =
        1 - imaginarySpectral u σ / (-(E.beta k)⁻¹ : ℝ) := by simp [div_eq_mul_inv, mul_comm]
    rw [he, imaginary_terminal_sq]
    have he₁ : (u / (σ * -(E.beta k)⁻¹)) ^ 2 = (E.beta k) ^ 2 * u ^ 2 / σ ^ 2 := by
      have hb := E.beta_pos k
      field_simp
    rw [he₁]
    have hh := Real.add_one_le_exp ((E.beta k) ^ 2 * u ^ 2 / σ ^ 2)
    apply (show 1 + (E.beta k) ^ 2 * u ^ 2 / σ ^ 2 ≤ _ by simpa only [add_comm] using hh).trans
    apply Real.exp_le_exp.mpr
    have hb := pow_le_pow_left₀ (E.beta_pos k).le (E.beta_upper k).le 2
    have hm := mul_le_mul_of_nonneg_right hb (show 0 ≤ u ^ 2 / σ ^ 2 by positivity)
    convert hm using 1 <;> ring

 theorem Discrete.spectral_inverse_sq_bound (E : Discrete) (t : ℕ) (u σ : ℝ) :
    ‖(Mixed.spectralProduct E.toMixed 0 t (imaginarySpectral u σ))⁻¹‖ ^ 2 ≤
      Real.exp (E.bounds.U ^ 2 * (t : ℝ) * u ^ 2 / σ ^ 2) := by
  rw [Mixed.spectralProduct, norm_inv, norm_prod, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
  simp only [Nat.zero_add]
  have hh := Finset.prod_le_prod₀ (fun k (_ : k ∈ Finset.range t) => sq_nonneg (‖Mixed.multiplier E.toMixed k (imaginarySpectral u σ)‖⁻¹))
    (fun k (_ : k ∈ Finset.range t) => by simpa only [norm_inv] using imaginary_multiplier_inverse_sq_bound E k u σ)
  apply hh.trans_eq
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end CollisionTail
