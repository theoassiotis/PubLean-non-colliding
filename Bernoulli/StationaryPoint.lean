module

public import Bernoulli.NewtonScale
public import Bernoulli.QuantitativeRoot
public import Bernoulli.StationarySelection

/-! Uniform minimum-modulus stationary points and their quadratic approximation. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Filter Set
open scoped Topology

namespace CollisionTail

/-- Definition 1.18, using the independently defined unique-minimizer rule. -/
noncomputable def stationaryShift {T : Type} (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) (t : T) (m : ℕ) : ℂ :=
  Stationary.normalized (S.sigma t) (iteratedDeriv 1 (phase t m))

/-- The complete conclusion of (77)--(78) for a real stationary point. -/
structure StationaryCertificate {T : Type} (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) (r CA : ℝ) (t : T) (m : ℕ) (u : ℝ) : Prop where
  small : |u| ≤ r / 2
  critical : iteratedDeriv 1 (phase t m) (u : ℂ) = 0
  least : Stationary.IsLeastZero (iteratedDeriv 1 (phase t m)) (u : ℂ)
  unique : ∀ v : ℂ, Stationary.IsLeastZero (iteratedDeriv 1 (phase t m)) v → v = (u : ℂ)
  selected : Stationary.selectedZero (iteratedDeriv 1 (phase t m)) = (u : ℂ)
  normalized : stationaryShift S phase t m = -(S.sigma t : ℂ) * (u : ℂ)
  approximation : ‖(u : ℂ) + iteratedDeriv 1 (phase t m) 0 / iteratedDeriv 2 (phase t m) 0‖ ≤
    CA * ‖iteratedDeriv 1 (phase t m) 0 / iteratedDeriv 2 (phase t m) 0‖ ^ 2
  newton_size : |u| ≤ 2 * |S.slope t m / S.curvature t m|

/-- Proposition 2.4 with endpoint-independent constants and thresholds. -/
def StationaryProperties {T : Type} [Preorder T] (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) : Prop :=
  ∃ r CA : ℝ, 0 < r ∧ r < S.spatial.bounds.Rtwo ∧ 0 < CA ∧
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
      ∃ u : ℝ, StationaryCertificate S phase r CA t m u

/-- The phase estimates give a unique real minimum-modulus zero. The reality
premise is proved directly from the actual real-pole formulas in both regimes. -/
theorem PhaseFamily.proposition_2_4 {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {clock : T → ℝ} (F : PhaseFamily S clock)
    (hm : Tendsto S.mean atTop atTop) (a : ℝ) (ha : 0 < a)
    (hclock : ∀ t, a * clock t ≤ S.mean t)
    (hreal : ∀ t m (x : ℝ), (F.jet t m 0 (x : ℂ)).im = 0) :
    StationaryProperties S F.phase := by
  obtain ⟨M, hM, hcount⟩ := S.count_sigma_eventually hm clock a ha hclock
  let D := S.spatial.bounds.derivativeBase
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let L := 4 * M * D ^ 3
  have hL : 0 < L := by dsimp [L]; positivity
  let r := min (S.spatial.bounds.Rtwo / 2) (2 * L)⁻¹
  have hr : 0 < r := lt_min (half_pos S.spatial.bounds.Rtwo_pos)
    (inv_pos.mpr (mul_pos (by norm_num) hL))
  have hrad : r < S.spatial.bounds.Rtwo :=
    (min_le_left _ _).trans_lt (half_lt_self S.spatial.bounds.Rtwo_pos)
  have hLr : L * r ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (S.spatial.bounds.Rtwo / 2) (2 * L)⁻¹) hL.le
    have heq : L * (2 * L)⁻¹ = 1 / 2 := by field_simp
    rw [heq] at h
    exact h
  have hCA : 0 < 4 * L := mul_pos (by norm_num) hL
  have hsmall := (S.newtonError_tendsto_zero hm).eventually (gt_mem_nhds (by positivity : 0 < r / 4))
  refine ⟨r, 4 * L, hr, hrad, hCA, ?_⟩
  filter_upwards [hcount, S.curvature_positive_eventually hm, S.newton_bound_eventually hm,
    hsmall] with t hct hcurv hnewton hε m hmwin
  obtain ⟨hlo, _, hb⟩ := hcurv m hmwin
  let b := S.curvature t m
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  let g (w : ℂ) := F.jet t m 0 w / (b : ℂ)
  let g' (w : ℂ) := F.jet t m 1 w / (b : ℂ)
  have hin (w : ℂ) (hw : ‖w‖ ≤ r) : w ∈ ball 0 S.spatial.bounds.Rtwo := by
    rw [mem_ball_iff_norm, sub_zero]
    exact hw.trans_lt hrad
  have hd (w : ℂ) (hw : ‖w‖ ≤ r) : HasDerivAt g (g' w) w :=
    (F.jet_derivative t m 0 w (PhaseFamily.small_mem_large _ (hin w hw))).div_const (b : ℂ)
  have hbound (w : ℂ) (hw : ‖w‖ ≤ r) : ‖g' w - 1‖ ≤ L * ‖w‖ := by
    have hv := F.curvature_variation t m (hin w hw)
    rw [F.curvature] at hv
    have hc := mul_le_mul_of_nonneg_left (hct m hmwin)
      (show 0 ≤ 2 * D ^ 3 * ‖w‖ by positivity)
    have hden := mul_le_mul_of_nonneg_left hlo
      (show 0 ≤ 4 * M * D ^ 3 * ‖w‖ by positivity)
    have heq : g' w - 1 = (F.jet t m 1 w - (b : ℂ)) / (b : ℂ) := by
      dsimp [g']
      field_simp
    rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    apply (div_le_iff₀ hb).mpr
    dsimp only [L]
    nlinarith
  have hrealg (x : ℝ) (_hx : |x| ≤ r) : (g (x : ℂ)).im = 0 := by
    dsimp only [g]
    simp only [Complex.div_im, hreal, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_div]
  have hg0 : g 0 = ((S.slope t m / S.curvature t m : ℝ) : ℂ) := by
    dsimp only [g, b]
    rw [F.slope, Complex.ofReal_div]
  have hzeroSmall : ‖g 0‖ ≤ r / 4 := by
    rw [hg0, Complex.norm_real, Real.norm_eq_abs]
    exact (hnewton m hmwin).trans hε.le
  obtain ⟨u, hu, hgu, huniq, husize, happ⟩ := QuantitativeRoot.exists_real_zero g g' r L
    hr hL.le hLr hd hbound hrealg hzeroSmall
  have hun : ‖(u : ℂ)‖ ≤ r := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hu
  have hcompat (w : ℂ) (hw : ‖w‖ ≤ r) :
      iteratedDeriv 1 (F.phase t m) w = 0 ↔ g w = 0 := by
    rw [F.iterated t m 0 w (PhaseFamily.small_mem_large _ (hin w hw))]
    dsimp only [g]
    simp only [div_eq_zero_iff, hbC, or_false]
  have huroot := (hcompat (u : ℂ) hun).mpr hgu
  have huniqActual : ∀ w : ℂ, ‖w‖ ≤ r → iteratedDeriv 1 (F.phase t m) w = 0 → w = (u : ℂ) :=
    fun w hw hz => huniq w hw ((hcompat w hw).mp hz)
  obtain ⟨hleast, hleastUnique⟩ := Stationary.least_of_unique_disk _ r (u : ℂ) hun huroot huniqActual
  refine ⟨u, ?_, huroot, hleast, hleastUnique, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · exact Stationary.selectedZero_eq _ _ hleast hleastUnique
  · exact Stationary.normalized_eq _ _ _ hleast hleastUnique
  · have hratio : iteratedDeriv 1 (F.phase t m) 0 / iteratedDeriv 2 (F.phase t m) 0 = g 0 := by
      rw [F.first_origin, F.second_origin, hg0, Complex.ofReal_div]
    rw [hratio]
    exact happ
  · simpa only [hg0, Complex.norm_real, Real.norm_eq_abs] using husize

/-- The selected points tend to zero uniformly over the full endpoint window. -/
theorem StationaryProperties.selected_small_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ} (P : StationaryProperties S phase)
    (hm : Tendsto S.mean atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
      ‖Stationary.selectedZero (iteratedDeriv 1 (phase t m))‖ < ε := by
  obtain ⟨_, _, _, _, _, ht⟩ := P
  have hsmall := (S.newtonError_tendsto_zero hm).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [ht, S.newton_bound_eventually hm, hsmall] with t ht hn hδ m hmwin
  obtain ⟨u, hu⟩ := ht m hmwin
  rw [hu.selected, Complex.norm_real, Real.norm_eq_abs]
  have h := hu.newton_size.trans (mul_le_mul_of_nonneg_left (hn m hmwin) (by norm_num))
  linarith

/-- The normalized saddle is real on the same endpoint window. -/
theorem StationaryProperties.shift_real_eventually {T : Type} [Preorder T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ} (P : StationaryProperties S phase) :
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m → (stationaryShift S phase t m).im = 0 := by
  obtain ⟨_, _, _, _, _, ht⟩ := P
  filter_upwards [ht] with t ht m hmwin
  obtain ⟨u, hu⟩ := ht m hmwin
  rw [hu.normalized]
  simp [Complex.mul_im]

end CollisionTail
