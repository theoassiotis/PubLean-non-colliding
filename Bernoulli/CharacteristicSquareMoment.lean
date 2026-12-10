module
public import Bernoulli.ImaginaryRho

/-! Uniform square integrability of the imaginary spectral observable from
the already proved normalized inverse-rate exponential moment. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem InverseRateMomentModel.coordinate_le_mean_slope {T : Type}
    (M : InverseRateMomentModel T) (t : T) (m : ℕ) :
    inverseRateCoordinate M.spatial.rate m ≤ M.mean t + |M.slope t m| := by
  have hpos := inv_pos.mpr (M.spatial.rate_pos m)
  have hs := le_abs_self (M.slope t m)
  unfold InverseRateMomentModel.slope inverseRateCoordinate at hs ⊢
  rw [Finset.sum_range_succ] at hs ⊢
  linarith

 theorem InverseRateMomentModel.imaginary_square_domination {T : Type}
    (M : InverseRateMomentModel T) (t : T) (σ u d D : ℝ) (c : ℂ)
    (hσ : 0 < σ) (hd : 0 < d) (hD : 0 ≤ D)
    (hlinear : d * (1 + M.clock t) ≤ σ ^ 2)
    (hfreq : 2 * u ^ 2 ≤ M.spatial.bounds.momentRadius * M.spatial.bounds.L * Real.sqrt d * σ)
    (hc : ‖c‖ ^ 2 ≤ Real.exp (D * (1 + M.clock t) * u ^ 2 / σ ^ 2)) (m : ℕ) :
    ‖rho M.spatial.rate m (imaginarySpectral u σ) * c‖ ^ 2 ≤
      Real.exp (((M.B / M.spatial.bounds.L + D) / d) * u ^ 2) *
        Real.exp (M.normalizedSlope t m) := by
  let T := 1 + M.clock t
  let L := M.spatial.bounds.L
  let δ := M.spatial.bounds.momentRadius
  have hT : 0 < T := by dsimp [T]; linarith [M.clock_nonneg t]
  have hL : 0 < L := M.spatial.bounds.L_pos
  have hδ : 0 < δ := M.spatial.bounds.momentRadius_pos
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hslo : Real.sqrt d * Real.sqrt T ≤ σ := by
    have hh := Real.sqrt_le_sqrt hlinear
    rwa [Real.sqrt_mul hd.le, Real.sqrt_sq_eq_abs, abs_of_pos hσ] at hh
  have hcoef : u ^ 2 / (σ ^ 2 * L) ≤ δ / (2 * Real.sqrt T) := by
    apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hσ) hL) (by positivity)).mpr
    have h₁ := mul_le_mul_of_nonneg_right hfreq hsT.le
    have h₂ := mul_le_mul_of_nonneg_left hslo (show 0 ≤ δ * L * σ by positivity)
    dsimp [δ, L] at *
    nlinarith
  have htime : T / σ ^ 2 ≤ d⁻¹ := by
    apply (div_le_iff₀ (sq_pos_of_pos hσ)).mpr
    have hh := mul_le_mul_of_nonneg_left hlinear (inv_pos.mpr hd).le
    calc
      T = d⁻¹ * (d * T) := by field_simp
      _ ≤ d⁻¹ * σ ^ 2 := hh
  have hmean : u ^ 2 / (σ ^ 2 * L) * M.mean t + D * T * u ^ 2 / σ ^ 2 ≤
      ((M.B / L + D) / d) * u ^ 2 := by
    calc
      _ ≤ u ^ 2 / (σ ^ 2 * L) * (M.B * T) + D * T * u ^ 2 / σ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (M.mean_le t) (by positivity)) le_rfl
      _ = ((M.B / L + D) * u ^ 2) * (T / σ ^ 2) := by ring
      _ ≤ ((M.B / L + D) * u ^ 2) * d⁻¹ :=
        mul_le_mul_of_nonneg_left htime (by have := M.B_pos; positivity)
      _ = _ := by ring
  have htail : u ^ 2 / (σ ^ 2 * L) * |M.slope t m| ≤ M.normalizedSlope t m :=
    mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have hcoord := mul_le_mul_of_nonneg_left (M.coordinate_le_mean_slope t m)
    (show 0 ≤ u ^ 2 / (σ ^ 2 * L) by positivity)
  have he : u ^ 2 / (σ ^ 2 * L) * inverseRateCoordinate M.spatial.rate m +
      D * T * u ^ 2 / σ ^ 2 ≤ ((M.B / L + D) / d) * u ^ 2 + M.normalizedSlope t m := by
    nlinarith
  rw [norm_mul, mul_pow]
  calc
    _ ≤ Real.exp (u ^ 2 / (σ ^ 2 * L) * inverseRateCoordinate M.spatial.rate m) *
        Real.exp (D * T * u ^ 2 / σ ^ 2) :=
      mul_le_mul (rho_imaginary_sq_bound M.spatial m u σ) hc (sq_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (u ^ 2 / (σ ^ 2 * L) * inverseRateCoordinate M.spatial.rate m + D * T * u ^ 2 / σ ^ 2) :=
      (Real.exp_add _ _).symm
    _ ≤ Real.exp (((M.B / L + D) / d) * u ^ 2 + M.normalizedSlope t m) := Real.exp_le_exp.mpr he
    _ = _ := Real.exp_add _ _

/-- A uniform L2 expectation bound, valid on a frequency window which grows
as a small positive power of Sigma (and therefore on the logarithmic window). -/
 theorem InverseRateMomentModel.imaginary_square_moment {T : Type}
    (M : InverseRateMomentModel T) (x : ℕ) (d D : ℝ) (hd : 0 < d) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : T) (σ u : ℝ) (c : ℂ), 0 < σ →
      d * (1 + M.clock t) ≤ σ ^ 2 →
      2 * u ^ 2 ≤ M.spatial.bounds.momentRadius * M.spatial.bounds.L * Real.sqrt d * σ →
      ‖c‖ ^ 2 ≤ Real.exp (D * (1 + M.clock t) * u ^ 2 / σ ^ 2) →
      Integrable (fun m => ‖rho M.spatial.rate m (imaginarySpectral u σ) * c‖ ^ 2) (M.law t x) ∧
        (∫ m, ‖rho M.spatial.rate m (imaginarySpectral u σ) * c‖ ^ 2 ∂M.law t x) ≤
          C * Real.exp (((M.B / M.spatial.bounds.L + D) / d) * u ^ 2) := by
  obtain ⟨C, hC, ht⟩ := M.normalized_exp_moment x
  refine ⟨C, hC, ?_⟩
  intro t σ u c hσ hlinear hfreq hc
  have hb := M.imaginary_square_domination t σ u d D c hσ hd hD hlinear hfreq hc
  have hi := (ht t).1.const_mul (Real.exp (((M.B / M.spatial.bounds.L + D) / d) * u ^ 2))
  have hiSq : Integrable (fun m => ‖rho M.spatial.rate m (imaginarySpectral u σ) * c‖ ^ 2) (M.law t x) :=
    hi.mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall (fun m => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖rho M.spatial.rate m (imaginarySpectral u σ) * c‖)] using hb m))
  refine ⟨hiSq, (integral_mono hiSq hi hb).trans ?_⟩
  rw [integral_const_mul]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (ht t).2 (Real.exp_pos _).le

end CollisionTail
