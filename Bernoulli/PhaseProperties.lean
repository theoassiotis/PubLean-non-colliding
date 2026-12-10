module

public import Bernoulli.PhaseFunctions

/-! Shared assembly of all four parts of Proposition 2.3. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Filter Set
open scoped Topology NNReal

namespace CollisionTail

/-- Analytic facts proved from the concrete logarithmic formulas. The asymptotic
bounds below are conclusions, not fields of this input structure. -/
structure PhaseFamily {T : Type} (S : ScaleData T) (clock : T → ℝ) where
  phase : T → ℕ → ℂ → ℂ
  jet : T → ℕ → ℕ → ℂ → ℂ
  holomorphic : ∀ t m, DifferentiableOn ℂ (phase t m) (ball 0 S.spatial.bounds.Rminus)
  iterated : ∀ t m n w, w ∈ ball 0 S.spatial.bounds.Rminus →
    iteratedDeriv (n + 1) (phase t m) w = jet t m n w
  jet_derivative : ∀ t m n w, w ∈ ball 0 S.spatial.bounds.Rminus →
    HasDerivAt (jet t m n) (jet t m (n + 1) w) w
  slope : ∀ t m, jet t m 0 0 = ((S.slope t m : ℝ) : ℂ)
  curvature : ∀ t m, jet t m 1 0 = ((S.curvature t m : ℝ) : ℂ)
  norm_bound : ∀ t m n w, ‖w‖ ≤ S.spatial.bounds.Rtwo →
    ‖jet t m n w‖ ≤ (n.factorial : ℝ) * S.spatial.bounds.derivativeBase ^ (n + 1) *
      ((m : ℝ) + 1 + clock t)

namespace PhaseFamily

variable {T : Type} {S : ScaleData T} {clock : T → ℝ}

theorem small_mem_large (b : Bounds) {w : ℂ} (hw : w ∈ ball 0 b.Rtwo) : w ∈ ball 0 b.Rminus := by
  have hn : ‖w‖ < b.Rtwo := by simpa only [mem_ball_iff_norm, sub_zero] using hw
  have hR := b.Rminus_pos
  rw [mem_ball_iff_norm, sub_zero]
  dsimp [Bounds.Rtwo] at hn
  linarith

/-- The local third-derivative bound controls the second derivative off the origin. -/
theorem curvature_variation (F : PhaseFamily S clock) (t : T) (m : ℕ) {w : ℂ}
    (hw : w ∈ ball 0 S.spatial.bounds.Rtwo) :
    ‖F.jet t m 1 w - F.jet t m 1 0‖ ≤
      2 * S.spatial.bounds.derivativeBase ^ 3 * ((m : ℝ) + 1 + clock t) * ‖w‖ := by
  have hd (z : ℂ) (hz : z ∈ ball 0 S.spatial.bounds.Rtwo) :
      HasDerivWithinAt (F.jet t m 1) (F.jet t m 2 z) (ball 0 S.spatial.bounds.Rtwo) z :=
    (F.jet_derivative t m 1 z (small_mem_large _ hz)).hasDerivWithinAt
  have hb (z : ℂ) (hz : z ∈ ball 0 S.spatial.bounds.Rtwo) :
      ‖F.jet t m 2 z‖ ≤ 2 * S.spatial.bounds.derivativeBase ^ 3 * ((m : ℝ) + 1 + clock t) := by
    have hn : ‖z‖ ≤ S.spatial.bounds.Rtwo :=
      (by simpa only [mem_ball_iff_norm, sub_zero] using hz : ‖z‖ < _).le
    simpa using F.norm_bound t m 2 z hn
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_ball (0 : ℂ) _)
    (mem_ball_self S.spatial.bounds.Rtwo_pos) hw
  simpa only [sub_zero] using h

theorem first_origin (F : PhaseFamily S clock) (t : T) (m : ℕ) :
    iteratedDeriv 1 (F.phase t m) 0 = ((S.slope t m : ℝ) : ℂ) := by
  rw [F.iterated t m 0 0 (mem_ball_self S.spatial.bounds.Rminus_pos), F.slope]

theorem second_origin (F : PhaseFamily S clock) (t : T) (m : ℕ) :
    iteratedDeriv 2 (F.phase t m) 0 = ((S.curvature t m : ℝ) : ℂ) := by
  rw [F.iterated t m 1 0 (mem_ball_self S.spatial.bounds.Rminus_pos), F.curvature]

end PhaseFamily

/-- Proposition 2.3 with all constants and thresholds uniform in the endpoint.
The first derivative at zero is real, so the signed inequalities use its real
part. The identity identifying it with a real number is included explicitly. -/
structure PhaseProperties {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (phase : T → ℕ → ℂ → ℂ) : Prop where
  holomorphic : ∀ t m, DifferentiableOn ℂ (phase t m) (ball 0 S.spatial.bounds.Rminus)
  first_origin : ∀ t m, iteratedDeriv 1 (phase t m) 0 = ((S.slope t m : ℝ) : ℂ)
  first_bounds : ∀ᶠ t in atTop, ∀ m : ℕ,
    S.lowerSlope t m * ((m : ℝ) - S.centre t) - 2 * S.gamma t * (S.centre t : ℝ) - 3 * S.cesaro.Λ / 2 ≤
      (iteratedDeriv 1 (phase t m) 0).re ∧
    (iteratedDeriv 1 (phase t m) 0).re ≤ S.upperSlope t m * ((m : ℝ) - S.centre t) +
      2 * S.gamma t * (S.centre t : ℝ) + 3 * S.cesaro.Λ / 2
  uniform_estimates : ∃ C₁ C₂ M₁ M₂ Cw : ℝ,
    0 < C₁ ∧ 0 < C₂ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < Cw ∧
    (∀ᶠ t in atTop, C₁ * S.sigma t ^ 2 ≤ (S.centre t : ℝ) ∧
      (S.centre t : ℝ) ≤ C₂ * S.sigma t ^ 2) ∧
    (∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
      ‖iteratedDeriv 1 (phase t m) 0‖ ≤ (S.spatial.bounds.L⁻¹ * C₁⁻¹ + 2) *
        Real.sqrt (S.gamma t) * (S.centre t : ℝ) + 3 * S.cesaro.Λ / 2) ∧
    (∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m → ∀ n : ℕ, 1 ≤ n →
      ∀ w ∈ ball 0 S.spatial.bounds.Rtwo,
        ‖iteratedDeriv n (phase t m) w‖ ≤ ((n - 1).factorial : ℝ) * M₁ * M₂ ^ n * S.sigma t ^ 2) ∧
    (∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m → ∀ w ∈ ball 0 S.spatial.bounds.Rtwo,
      ‖iteratedDeriv 2 (phase t m) w - (S.sigma t ^ 2 : ℝ)‖ ≤
        Cw * (Real.sqrt (S.gamma t) + ‖w‖) * S.sigma t ^ 2)

/-- The analytic and scale estimates combine into the complete phase proposition. -/
theorem PhaseFamily.proposition_2_3 {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {clock : T → ℝ} (F : PhaseFamily S clock)
    (hm : Tendsto S.mean atTop atTop) (a : ℝ) (ha : 0 < a)
    (hclock : ∀ t, a * clock t ≤ S.mean t) : PhaseProperties S F.phase := by
  let C₁ := (2 * S.upperConstant)⁻¹
  let C₂ := S.gap⁻¹
  let B := 3 + 2 * S.cesaro.Λ / a
  let M₁ := C₂ * B
  let D := S.spatial.bounds.derivativeBase
  let A := S.spatial.bounds.L⁻¹ ^ 2
  let Cw := A + 2 * M₁ * D ^ 3
  have hC₁ : 0 < C₁ := inv_pos.mpr (mul_pos (by norm_num) S.upperConstant_pos)
  have hC₂ : 0 < C₂ := inv_pos.mpr S.gap_pos
  have hΛ := S.cesaro.Λ_pos
  have hB : 0 < B := by dsimp [B]; positivity
  have hM₁ : 0 < M₁ := mul_pos hC₂ hB
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA : 0 ≤ A := sq_nonneg _
  have hCw : 0 < Cw := add_pos_of_nonneg_of_pos hA (by positivity)
  have hcount : ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
      (m : ℝ) + 1 + clock t ≤ M₁ * S.sigma t ^ 2 := by
    filter_upwards [S.window_size_eventually hm clock a ha hclock,
      S.centre_sigma_comparison hm] with t ht hcomp m hmwin
    calc
      _ ≤ B * (S.centre t : ℝ) := ht m hmwin
      _ ≤ B * (C₂ * S.sigma t ^ 2) := mul_le_mul_of_nonneg_left hcomp.2 hB.le
      _ = _ := by dsimp [M₁]; ring
  refine ⟨F.holomorphic, F.first_origin, ?_, C₁, C₂, M₁, D, Cw,
    hC₁, hC₂, hM₁, hD, hCw, S.centre_sigma_comparison hm, ?_, ?_, ?_⟩
  · filter_upwards [S.slope_bounds_eventually hm] with t ht m
    simpa only [F.first_origin, Complex.ofReal_re] using ht m
  · filter_upwards [S.slope_window_eventually hm] with t ht m hmwin
    rw [F.first_origin, Complex.norm_real, Real.norm_eq_abs]
    simpa only [C₁, inv_inv] using ht m hmwin
  · filter_upwards [hcount] with t ht m hmwin n hn w hw
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hlarge := PhaseFamily.small_mem_large S.spatial.bounds hw
    rw [F.iterated t m k w hlarge]
    have hsmall : ‖w‖ ≤ S.spatial.bounds.Rtwo :=
      (by simpa only [mem_ball_iff_norm, sub_zero] using hw : ‖w‖ < _).le
    have hb := F.norm_bound t m k w hsmall
    have hc := mul_le_mul_of_nonneg_left (ht m hmwin)
      (show 0 ≤ (k.factorial : ℝ) * D ^ (k + 1) by positivity)
    calc
      _ ≤ (k.factorial : ℝ) * D ^ (k + 1) * ((m : ℝ) + 1 + clock t) := hb
      _ ≤ (k.factorial : ℝ) * D ^ (k + 1) * (M₁ * S.sigma t ^ 2) := hc
      _ = _ := by simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  · filter_upwards [hcount, S.sigma_sq_eventually hm] with t ht hsq m hmwin w hw
    have hlarge := PhaseFamily.small_mem_large S.spatial.bounds hw
    rw [F.iterated t m 1 w hlarge]
    have hv := F.curvature_variation t m hw
    have hz : ‖F.jet t m 1 0 - (S.sigma t ^ 2 : ℝ)‖ ≤
        A * Real.sqrt (S.gamma t) * S.sigma t ^ 2 := by
      rw [F.curvature, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact S.curvature_window t m hsq hmwin
    have hsplit : ‖F.jet t m 1 w - (S.sigma t ^ 2 : ℝ)‖ ≤
        ‖F.jet t m 1 w - F.jet t m 1 0‖ + ‖F.jet t m 1 0 - (S.sigma t ^ 2 : ℝ)‖ :=
      by simpa only [dist_eq_norm] using dist_triangle (F.jet t m 1 w) (F.jet t m 1 0) ((S.sigma t ^ 2 : ℝ) : ℂ)
    have hc := mul_le_mul_of_nonneg_left (ht m hmwin)
      (show 0 ≤ 2 * D ^ 3 * ‖w‖ by positivity)
    have hsqrt := Real.sqrt_nonneg (S.gamma t)
    have hn := norm_nonneg w
    have hs := sq_nonneg (S.sigma t)
    dsimp only [Cw]
    nlinarith [mul_nonneg (mul_nonneg hA hn) hs,
      mul_nonneg (mul_nonneg (show 0 ≤ 2 * M₁ * D ^ 3 by positivity) hsqrt) hs]

end CollisionTail
