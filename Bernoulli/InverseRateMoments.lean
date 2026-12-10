module
public import Bernoulli.InverseRateExponentialMoment

/-! All real positive moments, with the diffusive normalization. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail
namespace InverseRateMomentModel
variable {T : Type} (M : InverseRateMomentModel T)

noncomputable def slope (t : T) (m : ℕ) : ℝ :=
  inverseRateCoordinate M.spatial.rate (m + 1) - M.mean t
noncomputable def normalizedSlope (t : T) (m : ℕ) : ℝ :=
  (M.spatial.bounds.momentRadius / (2 * Real.sqrt (1 + M.clock t))) * |M.slope t m|

 theorem normalizedSlope_nonneg (t : T) (m : ℕ) : 0 ≤ M.normalizedSlope t m := by
  unfold normalizedSlope
  exact mul_nonneg (div_nonneg M.spatial.bounds.momentRadius_pos.le (by positivity)) (abs_nonneg _)

 theorem normalized_exp_moment (x : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t,
    Integrable (fun m => Real.exp (M.normalizedSlope t m)) (M.law t x) ∧
      (∫ m, Real.exp (M.normalizedSlope t m) ∂M.law t x) ≤ C := by
  let δ := M.spatial.bounds.momentRadius
  let c := Real.exp (δ / (2 * M.spatial.bounds.L))
  have hc : 0 < c := Real.exp_pos _
  have hK : 0 < M.momentConstant x := by
    unfold momentConstant
    have := M.spatial.bounds.momentRadius_pos
    have := M.spatial.bounds.L_pos
    positivity
  refine ⟨c * (2 * M.momentConstant x), by positivity, ?_⟩
  intro t
  let T := 1 + M.clock t
  have hT : 1 ≤ T := by dsimp [T]; linarith [M.clock_nonneg t]
  have hTp : 0 < T := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTp
  have hs₁ : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT
  let u := δ / Real.sqrt T
  have hu : 0 < u := div_pos M.spatial.bounds.momentRadius_pos hs
  have hud : u ≤ δ := (div_le_iff₀ hs).mpr (by nlinarith [M.spatial.bounds.momentRadius_pos])
  have heq : T * u ^ 2 = δ ^ 2 := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt hTp.le]
    field_simp
  have hbound (m : ℕ) : Real.exp (M.normalizedSlope t m) ≤
      c * (M.centeredRho t (-u) m + M.centeredRho t u m) := by
    have hh := M.exp_centered_le t u hu hud m
    have hcoord : |M.slope t m| ≤ |inverseRateCoordinate M.spatial.rate m - M.mean t| + M.spatial.bounds.L⁻¹ := by
      unfold slope inverseRateCoordinate
      rw [Finset.sum_range_succ]
      have hh := abs_add_le (∑ k ∈ Finset.range m, (M.spatial.rate k)⁻¹ - M.mean t) (M.spatial.rate m)⁻¹
      rw [abs_of_pos (inv_pos.mpr (M.spatial.rate_pos m))] at hh
      have hi := (M.spatial.reciprocal_bounds m).2
      simpa only [add_sub_right_comm] using hh.trans (add_le_add le_rfl hi)
    have hcoef : M.spatial.bounds.momentRadius / (2 * Real.sqrt (1 + M.clock t)) = u / 2 := by dsimp [u, δ, T]; ring
    have hex : M.normalizedSlope t m ≤ δ / (2 * M.spatial.bounds.L) +
        (u / 2) * |inverseRateCoordinate M.spatial.rate m - M.mean t| := by
      unfold normalizedSlope
      rw [hcoef]
      have hh₁ := mul_le_mul_of_nonneg_left hcoord (show 0 ≤ u / 2 by positivity)
      have hh₂ := mul_le_mul_of_nonneg_right hud (inv_nonneg.mpr M.spatial.bounds.L_pos.le)
      dsimp [δ] at *
      simp only [div_eq_mul_inv, mul_inv_rev] at *
      norm_num at *
      nlinarith
    calc
      _ ≤ Real.exp (δ / (2 * M.spatial.bounds.L) +
          (u / 2) * |inverseRateCoordinate M.spatial.rate m - M.mean t|) := Real.exp_le_exp.mpr hex
      _ = c * Real.exp ((u / 2) * |inverseRateCoordinate M.spatial.rate m - M.mean t|) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hc.le
  have hiNeg := M.centeredRho_integrable t x (-u) (by simpa [abs_of_pos hu] using hud)
  have hiPos := M.centeredRho_integrable t x u (by simpa [abs_of_pos hu] using hud)
  have hi : Integrable (fun m => c * (M.centeredRho t (-u) m + M.centeredRho t u m)) (M.law t x) := by
    simpa only [Pi.add_apply] using (hiNeg.add hiPos).const_mul c
  have hiExp : Integrable (fun m => Real.exp (M.normalizedSlope t m)) (M.law t x) :=
    hi.mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall (fun m => by simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hbound m))
  refine ⟨hiExp, (integral_mono hiExp hi hbound).trans ?_⟩
  rw [integral_const_mul, integral_add hiNeg hiPos]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hn := M.centeredRho_integral_le t x (-u) (by simpa [abs_of_pos hu] using hud)
    (by simpa only [neg_sq] using heq.le)
  have hp := M.centeredRho_integral_le t x u (by simpa [abs_of_pos hu] using hud) heq.le
  linarith

 theorem moments (x : ℕ) (p : ℝ) (hp : 0 < p) : ∃ C : ℝ, 0 < C ∧ ∀ t,
    Integrable (fun m => |M.slope t m| ^ p) (M.law t x) ∧
      (∫ m, |M.slope t m| ^ p ∂M.law t x) ≤ C * (1 + M.clock t) ^ (p / 2) := by
  obtain ⟨C, hC, hmoment⟩ := M.normalized_exp_moment x
  let A := (2 / M.spatial.bounds.momentRadius) ^ p * (p + 1) ^ p
  have hA : 0 < A := by dsimp [A]; exact mul_pos (Real.rpow_pos_of_pos (by exact div_pos (by norm_num) M.spatial.bounds.momentRadius_pos) _) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  intro t
  have hT : 0 < 1 + M.clock t := by linarith [M.clock_nonneg t]
  have hs : 0 < Real.sqrt (1 + M.clock t) := Real.sqrt_pos.mpr hT
  have hδ := M.spatial.bounds.momentRadius_pos
  have heq (m : ℕ) : |M.slope t m| ^ p =
      (2 / M.spatial.bounds.momentRadius) ^ p * (1 + M.clock t) ^ (p / 2) *
        (M.normalizedSlope t m) ^ p := by
    have hr : |M.slope t m| = (2 / M.spatial.bounds.momentRadius) *
        Real.sqrt (1 + M.clock t) * M.normalizedSlope t m := by
      unfold normalizedSlope
      field_simp
    rw [hr, Real.mul_rpow (by positivity) (M.normalizedSlope_nonneg t m),
      Real.mul_rpow (by positivity) hs.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hT.le]
    rw [show (1 / 2 : ℝ) * p = p / 2 by ring]
  have hb (m : ℕ) : |M.slope t m| ^ p ≤
      (A * (1 + M.clock t) ^ (p / 2)) * Real.exp (M.normalizedSlope t m) := by
    rw [heq]
    have hh := mul_le_mul_of_nonneg_left (rpow_le_exp p (M.normalizedSlope t m) hp (M.normalizedSlope_nonneg t m))
      (show 0 ≤ (2 / M.spatial.bounds.momentRadius) ^ p * (1 + M.clock t) ^ (p / 2) by positivity)
    convert hh using 1; dsimp [A]; ring
  have hi := (hmoment t).1.const_mul (A * (1 + M.clock t) ^ (p / 2))
  have hiP : Integrable (fun m => |M.slope t m| ^ p) (M.law t x) :=
    hi.mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall (fun m => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hb m))
  refine ⟨hiP, (integral_mono hiP hi hb).trans ?_⟩
  rw [integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left (hmoment t).2
    (show 0 ≤ A * (1 + M.clock t) ^ (p / 2) by positivity)
  convert hh using 1; ring

theorem normalized_moments (x : ℕ) (p : ℝ) (hp : 0 < p) : ∃ C : ℝ, 0 < C ∧ ∀ t,
    Integrable (fun m => (M.normalizedSlope t m) ^ p) (M.law t x) ∧
      (∫ m, (M.normalizedSlope t m) ^ p ∂M.law t x) ≤ C := by
  obtain ⟨C, hC, ht⟩ := M.normalized_exp_moment x
  have ha : 0 < (p + 1) ^ p := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨(p + 1) ^ p * C, mul_pos ha hC, ?_⟩
  intro t
  have hb (m : ℕ) := rpow_le_exp p (M.normalizedSlope t m) hp (M.normalizedSlope_nonneg t m)
  have hi := (ht t).1.const_mul ((p + 1) ^ p)
  have hiP : Integrable (fun m => (M.normalizedSlope t m) ^ p) (M.law t x) :=
    hi.mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall (fun m => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (M.normalizedSlope_nonneg t m) _)] using hb m))
  refine ⟨hiP, (integral_mono hiP hi hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (ht t).2 ha.le

end InverseRateMomentModel
end CollisionTail
