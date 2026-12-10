module
public import Bernoulli.LocalizationModel

/-! Equations (155)--(159), uniformly bounding the spatial prefactors. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology
namespace CollisionTail

noncomputable def localizationPrefactor (E : Spatial) (x : ℕ) : ℝ :=
  (1 + E.bounds.Rminus / E.bounds.L) ^ (x + 1)

theorem localizationPrefactor_pos (E : Spatial) (x : ℕ) : 0 < localizationPrefactor E x := by
  have hR := E.bounds.Rminus_pos
  have hL := E.bounds.L_pos
  dsimp [localizationPrefactor]
  positivity

theorem localization_prefactor_bound (E : Spatial) (x y : ℕ) (w : ℝ) (hw : |w| ≤ E.bounds.Rminus) :
    ‖(1 - (w : ℂ) / (E.rate y : ℂ)) * rho E.rate x (w : ℂ)‖ ≤ localizationPrefactor E x := by
  have hR := E.bounds.Rminus_pos
  have hL := E.bounds.L_pos
  have hr := E.rate_pos y
  have hfactor : ‖1 - (w : ℂ) / (E.rate y : ℂ)‖ ≤ 1 + E.bounds.Rminus / E.bounds.L := by
    have hh := norm_sub_le (1 : ℂ) ((w : ℂ) / (E.rate y : ℂ))
    rw [norm_one, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hr] at hh
    exact hh.trans (add_le_add le_rfl (div_le_div₀ hR.le hw hL (E.rate_lower y).le))
  have hrho := Saddle.rho_norm_le E.rate E.bounds.L E.bounds.Rminus hL (fun k => (E.rate_lower k).le) x
    (w : ℂ) (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hw)
  rw [norm_mul, localizationPrefactor, pow_succ]
  exact (mul_le_mul hfactor hrho (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)

theorem LocalizationModel.tail_bound {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : LocalizationModel T) (t : T) (x y : ℕ) (w : ℝ)
    (hw : |w| < M.scales.spatial.bounds.Rminus) (A : Set ℕ)
    (hA : ∀ m ∈ A, realRho M.scales.spatial.rate y w ≤ realRho M.scales.spatial.rate m w) :
    (M.law t x).real A ≤ localizationPrefactor M.scales.spatial x *
      Real.exp (M.family.phase t y (w : ℂ)).re := by
  let _ := M.probability t x
  have hRL : M.scales.spatial.bounds.Rminus ≤ M.scales.spatial.bounds.L := min_le_left _ _
  have hwL : w < M.scales.spatial.bounds.L := (le_abs_self w).trans_lt (hw.trans_le hRL)
  have hh := rho_markov M.scales.spatial (M.law t x) y w hwL (M.integrable_rho t x w hw) A hA
  rw [M.phase_quotient t x y w hw, norm_mul, Complex.norm_exp] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (localization_prefactor_bound M.scales.spatial x y w hw.le) (Real.exp_pos _).le)

theorem LocalizationModel.upper_tail_bound {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : LocalizationModel T) (t : T) (x y : ℕ) (w : ℝ)
    (hw : |w| < M.scales.spatial.bounds.Rminus) (hw₀ : w ≤ 0) :
    (M.law t x).real {m | y ≤ m} ≤ localizationPrefactor M.scales.spatial x *
      Real.exp (M.family.phase t y (w : ℂ)).re :=
  M.tail_bound t x y w hw _ (fun _ hm => realRho_monotone M.scales.spatial w hw₀ hm)

theorem LocalizationModel.lower_tail_bound {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : LocalizationModel T) (t : T) (x y : ℕ) (w : ℝ)
    (hw : |w| < M.scales.spatial.bounds.Rminus) (hw₀ : 0 ≤ w) :
    (M.law t x).real {m | m ≤ y} ≤ localizationPrefactor M.scales.spatial x *
      Real.exp (M.family.phase t y (w : ℂ)).re := by
  have hRL : M.scales.spatial.bounds.Rminus ≤ M.scales.spatial.bounds.L := min_le_left _ _
  have hwL : w < M.scales.spatial.bounds.L := (le_abs_self w).trans_lt (hw.trans_le hRL)
  exact M.tail_bound t x y w hw _ (fun _ hm => realRho_antitone M.scales.spatial w hw₀ hwL hm)

end CollisionTail
