module
public import Bernoulli.Proposition211

/-! Real positive versions of (9) and the two eigenfunction Markov bounds. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set MeasureTheory Inhomogeneous
namespace CollisionTail

noncomputable def realRho (rate : ℕ → ℝ) (m : ℕ) (w : ℝ) : ℝ :=
  ∏ k ∈ Finset.range m, (1 - w / rate k)

theorem rho_ofReal (rate : ℕ → ℝ) (m : ℕ) (w : ℝ) :
    rho rate m (w : ℂ) = (realRho rate m w : ℂ) := by
  simp only [rho, realRho, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]

theorem realRho_succ (rate : ℕ → ℝ) (m : ℕ) (w : ℝ) :
    realRho rate (m + 1) w = realRho rate m w * (1 - w / rate m) := Finset.prod_range_succ _ _

theorem realRho_pos (E : Spatial) (m : ℕ) (w : ℝ) (hw : w < E.bounds.L) :
    0 < realRho E.rate m w := by
  apply Finset.prod_pos
  intro k _
  exact sub_pos.mpr ((div_lt_one (E.rate_pos k)).mpr (hw.trans (E.rate_lower k)))

theorem realRho_monotone (E : Spatial) (w : ℝ) (hw : w ≤ 0) : Monotone (fun m => realRho E.rate m w) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [realRho_succ]
  have hp := realRho_pos E m w (hw.trans_lt E.bounds.L_pos)
  have hd : w / E.rate m ≤ 0 := div_nonpos_of_nonpos_of_nonneg hw (E.rate_pos m).le
  nlinarith

theorem realRho_antitone (E : Spatial) (w : ℝ) (hw : 0 ≤ w) (hwL : w < E.bounds.L) :
    Antitone (fun m => realRho E.rate m w) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [realRho_succ]
  have hp := realRho_pos E m w hwL
  have hd : 0 ≤ w / E.rate m := div_nonneg hw (E.rate_pos m).le
  nlinarith

theorem norm_rho_ofReal (E : Spatial) (m : ℕ) (w : ℝ) (hw : w < E.bounds.L) :
    ‖rho E.rate m (w : ℂ)‖ = realRho E.rate m w := by
  rw [rho_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (realRho_pos E m w hw)]

theorem rho_markov (E : Spatial) (μ : Measure ℕ) [IsFiniteMeasure μ]
    (y : ℕ) (w : ℝ) (hw : w < E.bounds.L)
    (hi : Integrable (fun m => rho E.rate m (w : ℂ)) μ) (A : Set ℕ)
    (hA : ∀ m ∈ A, realRho E.rate y w ≤ realRho E.rate m w) :
    μ.real A ≤ ‖(∫ m, rho E.rate m (w : ℂ) ∂μ) / rho E.rate y (w : ℂ)‖ := by
  have hpos := realRho_pos E y w hw
  have hnorm (m : ℕ) := norm_rho_ofReal E m w hw
  have hint : Integrable (fun m => realRho E.rate m w) μ := by
    simpa only [hnorm] using hi.norm
  have hnon : ∀ m, 0 ≤ realRho E.rate m w := fun m => (realRho_pos E m w hw).le
  have hm := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnon) hint (realRho E.rate y w)
  have hmono := measureReal_mono (μ := μ) (show A ⊆ {m | realRho E.rate y w ≤ realRho E.rate m w} from hA)
  have hcast : (∫ m, rho E.rate m (w : ℂ) ∂μ) = ((∫ m, realRho E.rate m w ∂μ : ℝ) : ℂ) := by
    simp_rw [rho_ofReal]
    exact integral_ofReal
  rw [hcast, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg hnon), hnorm]
  apply (le_div_iff₀ hpos).mpr
  have hh := mul_le_mul_of_nonneg_left hmono hpos.le
  nlinarith

end CollisionTail
