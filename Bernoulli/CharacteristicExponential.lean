module
public import Bernoulli.CharacteristicPhase
public import Mathlib.Analysis.Complex.Convex

/-! Exponential comparison with a bound on real parts only. This avoids any
unproved exponential moment for the random Taylor error in Proposition 3.5. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem exp_sub_exp_le_halfplane (z w : ℂ) (a : ℝ) (hz : z.re ≤ a) (hw : w.re ≤ a) :
    ‖Complex.exp z - Complex.exp w‖ ≤ Real.exp a * ‖z - w‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x.re ≤ a) => (Complex.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx => by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hx)
    (convex_halfSpace_re_le a) hw hz

noncomputable def imaginarySpectral (u σ : ℝ) : ℂ := -I * (u : ℂ) / (σ : ℂ)

 theorem imaginarySpectral_norm (u σ : ℝ) (hσ : 0 < σ) :
    ‖imaginarySpectral u σ‖ = |u| / σ := by
  simp [imaginarySpectral, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hσ]

 theorem imaginarySpectral_re (u σ : ℝ) : (imaginarySpectral u σ).re = 0 := by
  simp [imaginarySpectral, Complex.div_re, Complex.mul_re, Complex.mul_im]

 theorem imaginary_quadratic_re (a b u σ : ℝ) :
    (-(a : ℂ) * imaginarySpectral u σ - (b : ℂ) * imaginarySpectral u σ ^ 2 / 2).re =
      b * u ^ 2 / (2 * σ ^ 2) := by
  have hs : imaginarySpectral u σ ^ 2 = -((u ^ 2 / σ ^ 2 : ℝ) : ℂ) := by
    simp [imaginarySpectral, mul_pow, div_pow, Complex.I_sq, neg_div]
  calc
    _ = (-(a : ℂ) * imaginarySpectral u σ + ((b * (u ^ 2 / σ ^ 2) / 2 : ℝ) : ℂ)).re := by
      congr 1
      rw [hs]
      push_cast
      ring
    _ = _ := by
      rw [Complex.add_re, Complex.ofReal_re]
      have hz : (-(a : ℂ) * imaginarySpectral u σ).re = 0 := by
        simp [Complex.mul_re, imaginarySpectral_re]
      rw [hz]
      ring

/-- The centered exponent before the terminal rho factor. -/
noncomputable def characteristicExponentError {T : Type} (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) (t : T) (m : ℕ) (u : ℝ) : ℂ :=
  -phase t m (imaginarySpectral u (S.sigma t)) -
    (I * (u : ℂ) * ((stationaryShift S phase t m).re : ℂ) + ((u ^ 2 / 2 : ℝ) : ℂ))

 theorem characteristic_exponent_error_bound {T : Type} (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) (t : T) (m : ℕ) (u H E A ε : ℝ)
    (hσ : 0 < S.sigma t) (_hH : 0 ≤ H)
    (hTaylor : ‖phase t m (imaginarySpectral u (S.sigma t)) -
      (S.slope t m : ℂ) * imaginarySpectral u (S.sigma t) -
      (S.curvature t m : ℂ) * imaginarySpectral u (S.sigma t) ^ 2 / 2‖ ≤
        H * S.sigma t ^ 2 * ‖imaginarySpectral u (S.sigma t)‖ ^ 3)
    (hshift : |(stationaryShift S phase t m).re - S.slope t m / S.sigma t| ≤ E)
    (hcurv : |S.curvature t m - S.sigma t ^ 2| ≤ A * ε * S.sigma t ^ 2) :
    ‖characteristicExponentError S phase t m u‖ ≤
      H * |u| ^ 3 / S.sigma t + |u| * E + u ^ 2 / 2 * A * ε := by
  let w := imaginarySpectral u (S.sigma t)
  let rem := phase t m w - (S.slope t m : ℂ) * w - (S.curvature t m : ℂ) * w ^ 2 / 2
  let d := (S.slope t m / S.sigma t) - (stationaryShift S phase t m).re
  let e := S.curvature t m / S.sigma t ^ 2 - 1
  have hrem : ‖rem‖ ≤ H * |u| ^ 3 / S.sigma t := by
    have hh := hTaylor
    rw [imaginarySpectral_norm u _ hσ] at hh
    convert hh using 1; field_simp
  have hd : |d| ≤ E := by simpa only [d, abs_sub_comm] using hshift
  have he : |e| ≤ A * ε := by
    have heq : e = (S.curvature t m - S.sigma t ^ 2) / S.sigma t ^ 2 := by dsimp [e]; field_simp
    rw [heq, abs_div, abs_of_pos (sq_pos_of_pos hσ)]
    exact (div_le_iff₀ (sq_pos_of_pos hσ)).mpr hcurv
  have hid : ‖I * (u : ℂ) * (d : ℂ)‖ ≤ |u| * E := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg u)
  have hie : ‖((u ^ 2 / 2 : ℝ) : ℂ) * (e : ℂ)‖ ≤ u ^ 2 / 2 * A * ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
  have hidt : characteristicExponentError S phase t m u =
      -rem + I * (u : ℂ) * (d : ℂ) + ((u ^ 2 / 2 : ℝ) : ℂ) * (e : ℂ) := by
    dsimp [characteristicExponentError, rem, d, e, w, imaginarySpectral]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hidt]
  have hh := (norm_add_le (-rem + I * (u : ℂ) * (d : ℂ)) (((u ^ 2 / 2 : ℝ) : ℂ) * (e : ℂ))).trans
    (add_le_add (norm_add_le (-rem) (I * (u : ℂ) * (d : ℂ))) le_rfl)
  rw [norm_neg] at hh
  exact hh.trans (add_le_add (add_le_add hrem hid) hie)

end CollisionTail
