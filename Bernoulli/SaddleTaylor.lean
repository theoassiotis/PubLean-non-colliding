module
public import Bernoulli.LocalDescentEstimate
public import Bernoulli.LocalDescentCurve

/-! A third-derivative bound gives the cubic phase remainder needed by the
Gaussian estimates and the complementary-contour decay in Proposition 2.11. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set
namespace Saddle

theorem phase_remainder (f g g₁ g₂ : ℂ → ℂ) (D : Set ℂ) (u z : ℂ) (H : ℝ)
    (hH : 0 ≤ H) (hD : closedBall u ‖z - u‖ ⊆ D)
    (hdf : ∀ w ∈ D, HasDerivAt f (g w) w)
    (hd : ∀ w ∈ D, HasDerivAt g (g₁ w) w)
    (hd₁ : ∀ w ∈ D, HasDerivAt g₁ (g₂ w) w)
    (hb : ∀ w ∈ D, ‖g₂ w‖ ≤ H) (hzero : g u = 0) :
    ‖f z - f u - g₁ u * (z - u) ^ 2 / 2‖ ≤ H * ‖z - u‖ ^ 3 := by
  let K := closedBall u ‖z - u‖
  have hu : u ∈ K := mem_closedBall_self (norm_nonneg _)
  have hz : z ∈ K := by simp only [K, mem_closedBall, dist_eq_norm, le_refl]
  have hrem (w : ℂ) (hw : w ∈ K) :
      ‖g w - g₁ u * (w - u)‖ ≤ H * ‖z - u‖ ^ 2 := by
    have hwu : ‖w - u‖ ≤ ‖z - u‖ := by simpa only [K, mem_closedBall, dist_eq_norm] using hw
    have hball : closedBall u ‖w - u‖ ⊆ D :=
      (closedBall_subset_closedBall hwu).trans hD
    exact (LocalDescent.first_remainder g g₁ g₂ D u w H hH hball hd hd₁ hb hzero).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwu 2) hH)
  have he (w : ℂ) (hw : w ∈ K) :
      HasDerivWithinAt (fun x => f x - f u - g₁ u * (x - u) ^ 2 / 2)
        (g w - g₁ u * (w - u)) K w := by
    convert! (((hdf w (hD hw)).sub_const (f u)).sub
      ((((hasDerivAt_id w).sub_const u).fun_pow 2).const_mul (g₁ u) |>.div_const 2)).hasDerivWithinAt using 1
    simp only [id_eq]
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le he hrem
    (convex_closedBall u _) hu hz
  simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, sub_zero,
    pow_succ, mul_assoc] using h

theorem quadratic_curve_error (f : ℂ → ℂ) (u θ b K : ℝ) (hb : 0 ≤ b) (_hK : 0 ≤ K)
    (hθ : |θ| ≤ 1) (hχ : |LocalDescent.correction f (u : ℂ) θ| ≤ K * |θ| ^ 2) :
    ‖(b : ℂ) * ((LocalDescent.curve f u θ - (u : ℂ)) ^ 2 + (θ : ℂ) ^ 2) / 2‖ ≤
      (b * K + b * K ^ 2 / 2) * |θ| ^ 3 := by
  let χ := LocalDescent.correction f (u : ℂ) θ
  have heq : (b : ℂ) * ((LocalDescent.curve f u θ - (u : ℂ)) ^ 2 + (θ : ℂ) ^ 2) / 2 =
      (b : ℂ) * I * (θ : ℂ) * (χ : ℂ) + (b : ℂ) * (χ : ℂ) ^ 2 / 2 := by
    dsimp [LocalDescent.curve, χ]
    ring_nf
    simp [Complex.I_sq]
  rw [heq]
  have hnorm := norm_add_le ((b : ℂ) * I * (θ : ℂ) * (χ : ℂ)) ((b : ℂ) * (χ : ℂ) ^ 2 / 2)
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hb, Complex.norm_ofNat] at hnorm
  have hp : |χ| ^ 2 ≤ K ^ 2 * |θ| ^ 4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg χ) hχ 2
    nlinarith
  have hs : |θ| ^ 4 ≤ |θ| ^ 3 := pow_le_pow_of_le_one (abs_nonneg θ) hθ (by omega)
  have hc := mul_le_mul_of_nonneg_left hχ (show 0 ≤ b * |θ| by positivity)
  have hc' := mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg K))) hb
  nlinarith

theorem curve_remainder (f g g₁ g₂ : ℂ → ℂ) (u θ K H b : ℝ) (D : Set ℂ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hb : 0 ≤ b) (hθ : |θ| ≤ 1)
    (hχ : |LocalDescent.correction f (u : ℂ) θ| ≤ K * |θ| ^ 2)
    (hD : closedBall (u : ℂ) ‖LocalDescent.curve f u θ - (u : ℂ)‖ ⊆ D)
    (hdf : ∀ w ∈ D, HasDerivAt f (g w) w)
    (hd : ∀ w ∈ D, HasDerivAt g (g₁ w) w)
    (hd₁ : ∀ w ∈ D, HasDerivAt g₁ (g₂ w) w)
    (hbound : ∀ w ∈ D, ‖g₂ w‖ ≤ H)
    (hzero : g (u : ℂ) = 0) (hcurv : g₁ (u : ℂ) = (b : ℂ)) :
    ‖f (LocalDescent.curve f u θ) - f (u : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2 / 2‖ ≤
      (H * (1 + K) ^ 3 + b * K + b * K ^ 2 / 2) * |θ| ^ 3 := by
  let z := LocalDescent.curve f u θ
  have hp := phase_remainder f g g₁ g₂ D (u : ℂ) z H hH hD hdf hd hd₁ hbound hzero
  rw [hcurv] at hp
  have hn := LocalDescent.curve_distance f u θ K hK hθ hχ
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 3) hH
  have hq := quadratic_curve_error f u θ b K hb hK hθ hχ
  have heq : f z - f (u : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2 / 2 =
      (f z - f (u : ℂ) - (b : ℂ) * (z - (u : ℂ)) ^ 2 / 2) +
        (b : ℂ) * ((z - (u : ℂ)) ^ 2 + (θ : ℂ) ^ 2) / 2 := by ring
  rw [heq]
  exact (norm_add_le _ _).trans (by nlinarith)

end Saddle
