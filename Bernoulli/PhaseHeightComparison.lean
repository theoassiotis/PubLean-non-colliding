module
public import Bernoulli.SurvivalRatio

/-! Uniform quadratic phase-height control at the selected stationary point. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace Saddle

theorem quadratic_error_of_second_bound (f g h : ℂ → ℂ) (u z b : ℂ) (D : ℝ)
    (hD : 0 ≤ D) (hcrit : g u = 0)
    (hdf : ∀ w ∈ closedBall u ‖z - u‖, HasDerivAt f (g w) w)
    (hdg : ∀ w ∈ closedBall u ‖z - u‖, HasDerivAt g (h w) w)
    (hbound : ∀ w ∈ closedBall u ‖z - u‖, ‖h w - b‖ ≤ D) :
    ‖f z - f u - b * (z - u) ^ 2 / 2‖ ≤ D * ‖z - u‖ ^ 2 := by
  let K := closedBall u ‖z - u‖
  have hu : u ∈ K := mem_closedBall_self (norm_nonneg _)
  have hz : z ∈ K := by simp only [K, mem_closedBall, dist_eq_norm, le_refl]
  have he (w : ℂ) (hw : w ∈ K) :
      HasDerivWithinAt (fun x => g x - b * (x - u)) (h w - b) K w := by
    convert! ((hdg w hw).sub (((hasDerivAt_id w).sub_const u).const_mul b)).hasDerivWithinAt using 1
    ring
  have hv (w : ℂ) (hw : w ∈ K) : ‖g w - b * (w - u)‖ ≤ D * ‖z - u‖ := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le he hbound
      (convex_closedBall u _) hu hw
    simp only [hcrit, sub_self, mul_zero, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by simpa only [K, mem_closedBall, dist_eq_norm] using hw) hD)
  have hf (w : ℂ) (hw : w ∈ K) :
      HasDerivWithinAt (fun x => f x - f u - b * (x - u) ^ 2 / 2)
        (g w - b * (w - u)) K w := by
    convert! (((hdf w hw).sub_const (f u)).sub
      (((((hasDerivAt_id w).sub_const u).fun_pow 2).const_mul b).div_const 2)).hasDerivWithinAt using 1
    simp only [id_eq]
    ring
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hv (convex_closedBall u _) hu hz
  simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, sub_zero, pow_two, mul_assoc] using hh

end Saddle
namespace CollisionTail

theorem stationary_size_sqrt_gamma {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {clock : T → ℝ} (F : PhaseFamily S clock)
    (V : StationaryProperties S F.phase) (hm : Tendsto S.mean atTop atTop) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop, ∀ m, S.inWindow t m →
      |saddle (F.phase t m)| ≤ B * Real.sqrt (S.gamma t) := by
  obtain ⟨_, _, _, _, _, hv⟩ := V
  let B := 2 * (2 * (S.spatial.bounds.L⁻¹ * (2 * S.upperConstant) + 2) * S.gap⁻¹ + 3 * S.cesaro.Λ)
  have hB : 0 < B := by
    have := S.spatial.bounds.L_pos
    have := S.upperConstant_pos
    have := S.gap_pos
    have := S.cesaro.Λ_pos
    dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  filter_upwards [hv, S.newton_bound_eventually hm, S.sigma_inv_le_sqrt_gamma_eventually hm,
    (S.sigma_tendsto hm).eventually (eventually_ge_atTop 1)] with t hv hn hγ hσ m hmwin
  obtain ⟨u, U⟩ := hv m hmwin
  have hueq : saddle (F.phase t m) = u := by rw [saddle, U.selected, Complex.ofReal_re]
  have hi : (S.sigma t)⁻¹ ^ 2 ≤ Real.sqrt (S.gamma t) := by
    have hσinv : (S.sigma t)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hσ
    have hσinv0 : 0 ≤ (S.sigma t)⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith
  have hnu := U.newton_size.trans (mul_le_mul_of_nonneg_left (hn m hmwin) (by norm_num))
  rw [hueq]
  dsimp [ScaleData.newtonError, B] at *
  nlinarith [mul_le_mul_of_nonneg_left hi S.cesaro.Λ_pos.le]

theorem PhaseFamily.hasDerivAt_small {T : Type} {S : ScaleData T} {clock : T → ℝ}
    (F : PhaseFamily S clock) (t : T) (m : ℕ) (w : ℂ)
    (hw : w ∈ ball 0 S.spatial.bounds.Rtwo) : HasDerivAt (F.phase t m) (F.jet t m 0 w) w := by
  have hl := PhaseFamily.small_mem_large S.spatial.bounds hw
  have hd := (F.holomorphic t m w hl).differentiableAt (isOpen_ball.mem_nhds hl)
  rw [← F.iterated t m 0 w hl]
  simpa only [Nat.zero_add, iteratedDeriv_one] using hd.hasDerivAt

theorem PhaseFamily.saddle_height_error {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {clock : T → ℝ} (F : PhaseFamily S clock)
    (P : PhaseProperties S F.phase) (V : StationaryProperties S F.phase)
    (SP : SaddleProperties S F.phase) (hm : Tendsto S.mean atTop atTop)
    (hzero : ∀ t m, F.phase t m 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ m, S.inWindow t m →
      ‖F.phase t m (saddle (F.phase t m) : ℂ) +
        (S.sigma t ^ 2 : ℝ) * (saddle (F.phase t m) : ℂ) ^ 2 / 2‖ ≤
        C * Real.sqrt (S.gamma t) * (S.sigma t ^ 2 * saddle (F.phase t m) ^ 2) := by
  obtain ⟨B, hB, hsize⟩ := stationary_size_sqrt_gamma F V hm
  obtain ⟨_, _, _, _, Cw, _, _, _, _, hCw, _, _, _, hcompare⟩ := P.uniform_estimates
  obtain ⟨_, _, _, _, _, _, _, hcert⟩ := SP
  refine ⟨Cw * (1 + 2 * B), by positivity, ?_⟩
  filter_upwards [hsize, hcompare, hcert] with t hsize hcompare hcert m hmwin
  let u := saddle (F.phase t m)
  let D := Cw * (1 + 2 * B) * Real.sqrt (S.gamma t) * S.sigma t ^ 2
  have C := hcert m hmwin
  have hu : |u| < S.spatial.bounds.Rtwo / 4 := C.small
  have hball (w : ℂ) (hw : w ∈ closedBall (u : ℂ) ‖(0 : ℂ) - (u : ℂ)‖) :
      w ∈ ball 0 S.spatial.bounds.Rtwo ∧ ‖w‖ ≤ 2 * |u| := by
    have hd : ‖w - (u : ℂ)‖ ≤ |u| := by
      simpa only [mem_closedBall, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] using hw
    have hh := norm_le_insert' w (u : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at hh
    have hn : ‖w‖ ≤ 2 * |u| := by linarith
    exact ⟨by rw [mem_ball_iff_norm, sub_zero]; linarith [abs_nonneg u], hn⟩
  have hh := Saddle.quadratic_error_of_second_bound (F.phase t m) (F.jet t m 0) (F.jet t m 1)
    (u : ℂ) 0 (S.sigma t ^ 2 : ℝ) D (by dsimp [D]; positivity)
    (by rw [← F.iterated t m 0 (u : ℂ) (PhaseFamily.small_mem_large _ (hball _ (mem_closedBall_self (norm_nonneg _))).1)]; exact C.critical)
    (fun w hw => F.hasDerivAt_small t m w (hball w hw).1)
    (fun w hw => F.jet_derivative t m 0 w (PhaseFamily.small_mem_large _ (hball w hw).1))
    (by
      intro w hw
      have hcw := hcompare m hmwin w (hball w hw).1
      rw [F.iterated t m 1 w (PhaseFamily.small_mem_large _ (hball w hw).1)] at hcw
      apply hcw.trans
      have hs := hsize m hmwin
      have hb : ‖w‖ ≤ 2 * B * Real.sqrt (S.gamma t) := by linarith [(hball w hw).2]
      have hp := mul_le_mul_of_nonneg_left hb hCw.le
      have hp' := mul_le_mul_of_nonneg_right hp (sq_nonneg (S.sigma t))
      dsimp [D]
      nlinarith only [hp'])
  have hid : F.phase t m 0 - F.phase t m (u : ℂ) -
      (S.sigma t ^ 2 : ℝ) * ((0 : ℂ) - (u : ℂ)) ^ 2 / 2 =
      -(F.phase t m (u : ℂ) + (S.sigma t ^ 2 : ℝ) * (u : ℂ) ^ 2 / 2) := by
    rw [hzero]; ring
  rw [hid, norm_neg] at hh
  simp only [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hh
  exact hh.trans_eq (by dsimp [D]; ring)

theorem exp_quadratic_error (z : ℂ) (v δ : ℝ) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 4)
    (hz : ‖z - ((-v ^ 2 / 2 : ℝ) : ℂ)‖ ≤ δ * v ^ 2) :
    Real.exp z.re ≤ 1 ∧
      ‖Complex.exp z - (Real.exp (-v ^ 2 / 2) : ℝ)‖ ≤ 4 * δ := by
  have hre := (Complex.re_le_norm (z - ((-v ^ 2 / 2 : ℝ) : ℂ))).trans hz
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  have hmul := mul_le_mul_of_nonneg_right hsmall (sq_nonneg v)
  have hhalf : z.re ≤ -v ^ 2 / 4 := by nlinarith
  have hbase : ((-v ^ 2 / 2 : ℝ) : ℂ).re ≤ -v ^ 2 / 4 := by simp only [Complex.ofReal_re]; nlinarith [sq_nonneg v]
  have he := exp_sub_exp_le_halfplane z ((-v ^ 2 / 2 : ℝ) : ℂ) (-v ^ 2 / 4) hhalf hbase
  rw [← Complex.ofReal_exp] at he
  have hquad : v ^ 2 * Real.exp (-v ^ 2 / 4) ≤ 4 := by
    have hh : v ^ 2 / 4 ≤ Real.exp (v ^ 2 / 4) := by linarith [Real.add_one_le_exp (v ^ 2 / 4)]
    have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-v ^ 2 / 4)).le
    rw [← Real.exp_add] at hh'
    rw [show v ^ 2 / 4 + -v ^ 2 / 4 = 0 by ring, Real.exp_zero] at hh'
    nlinarith
  refine ⟨(Real.exp_le_one_iff).mpr (hhalf.trans (by nlinarith [sq_nonneg v])), ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hz (Real.exp_pos (-v ^ 2 / 4)).le
  have h₂ := mul_le_mul_of_nonneg_left hquad hδ
  nlinarith only [he, h₁, h₂]

theorem PhaseFamily.saddle_exponential_error {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {clock : T → ℝ} (F : PhaseFamily S clock)
    (P : PhaseProperties S F.phase) (V : StationaryProperties S F.phase)
    (SP : SaddleProperties S F.phase) (hm : Tendsto S.mean atTop atTop)
    (hzero : ∀ t m, F.phase t m 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ m, S.inWindow t m →
      Real.exp (F.phase t m (saddle (F.phase t m) : ℂ)).re ≤ 1 ∧
      ‖Complex.exp (F.phase t m (saddle (F.phase t m) : ℂ)) -
        (Real.exp (-(S.sigma t * saddle (F.phase t m)) ^ 2 / 2) : ℝ)‖ ≤
        C * Real.sqrt (S.gamma t) := by
  obtain ⟨C, hC, ht⟩ := F.saddle_height_error P V SP hm hzero
  have hsmall := (S.sqrt_gamma_tendsto_zero hm).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * C)))
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [ht, hsmall] with t ht hs m hmwin
  have hδ : C * Real.sqrt (S.gamma t) ≤ 1 / 4 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 4 * C)).mp hs
    linarith
  have hn : ‖F.phase t m (saddle (F.phase t m) : ℂ) -
      ((-(S.sigma t * saddle (F.phase t m)) ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      (C * Real.sqrt (S.gamma t)) * (S.sigma t * saddle (F.phase t m)) ^ 2 := by
    convert! ht m hmwin using 1
    · congr 1
      push_cast
      ring
    · ring
  have he := exp_quadratic_error _ _ _ (by positivity) hδ hn
  exact ⟨he.1, he.2.trans_eq (by ring)⟩

end CollisionTail
