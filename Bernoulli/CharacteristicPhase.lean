module
public import Bernoulli.Proposition34

/-! The phase expansion and Newton comparison used in Proposition 3.5.
The expansion is an actual Taylor estimate, not a formal logarithmic series. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem PhaseFamily.quadratic_remainder {T : Type} {S : ScaleData T} {clock : T → ℝ}
    (F : PhaseFamily S clock) (t : T) (m : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hzero : F.phase t m 0 = 0) (w : ℂ) (hw : ‖w‖ < S.spatial.bounds.Rtwo)
    (hthird : ∀ z ∈ ball 0 S.spatial.bounds.Rtwo, ‖F.jet t m 2 z‖ ≤ H) :
    ‖F.phase t m w - (S.slope t m : ℂ) * w - (S.curvature t m : ℂ) * w ^ 2 / 2‖ ≤
      H * ‖w‖ ^ 3 := by
  let D := ball (0 : ℂ) S.spatial.bounds.Rtwo
  have hD : closedBall (0 : ℂ) ‖w - 0‖ ⊆ D := by
    intro z hz
    rw [mem_closedBall_iff_norm, sub_zero, sub_zero] at hz
    exact mem_ball_iff_norm.mpr (by simpa only [sub_zero] using hz.trans_lt hw)
  have hdf (z : ℂ) (hz : z ∈ D) : HasDerivAt (F.phase t m) (F.jet t m 0 z) z := by
    have hl := PhaseFamily.small_mem_large S.spatial.bounds hz
    have hd := (F.holomorphic t m z hl).differentiableAt (isOpen_ball.mem_nhds hl)
    simpa only [← F.iterated t m 0 z hl, Nat.zero_add, iteratedDeriv_one] using hd.hasDerivAt
  have hh := Saddle.phase_remainder
    (fun z => F.phase t m z - F.jet t m 0 0 * z)
    (fun z => F.jet t m 0 z - F.jet t m 0 0)
    (F.jet t m 1) (F.jet t m 2) D 0 w H hH hD
    (fun z hz => by
      convert! (hdf z hz).sub ((hasDerivAt_id z).const_mul (F.jet t m 0 0)) using 1
      simp)
    (fun z hz => (F.jet_derivative t m 0 z (PhaseFamily.small_mem_large _ hz)).sub_const _)
    (fun z hz => F.jet_derivative t m 1 z (PhaseFamily.small_mem_large _ hz))
    hthird (sub_self _)
  simpa only [hzero, F.slope, F.curvature, mul_zero, sub_zero] using hh

 theorem PhaseProperties.quadratic_remainder_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {clock : T → ℝ} (F : PhaseFamily S clock)
    (P : PhaseProperties S F.phase) (hzero : ∀ t m, F.phase t m 0 = 0) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ t in atTop, ∀ m, S.inWindow t m →
      ∀ w : ℂ, ‖w‖ < S.spatial.bounds.Rtwo →
        ‖F.phase t m w - (S.slope t m : ℂ) * w - (S.curvature t m : ℂ) * w ^ 2 / 2‖ ≤
          H * S.sigma t ^ 2 * ‖w‖ ^ 3 := by
  obtain ⟨_, _, M₁, M₂, _, _, _, hM₁, hM₂, _, _, _, ht, _⟩ := P.uniform_estimates
  refine ⟨2 * M₁ * M₂ ^ 3, by positivity, ?_⟩
  filter_upwards [ht] with t ht m hmwin w hw
  apply F.quadratic_remainder t m (2 * M₁ * M₂ ^ 3 * S.sigma t ^ 2)
    (by positivity) (hzero t m) w hw
  intro z hz
  have hh := ht m hmwin 3 (by norm_num) z hz
  rw [F.iterated t m 2 z (PhaseFamily.small_mem_large _ hz)] at hh
  simpa using hh

/-- The quantitative Newton estimate (204), in the real normalization. -/
 theorem StationaryCertificate.shift_slope_error {T : Type} {S : ScaleData T}
    {phase : T → ℕ → ℂ → ℂ} {r CA : ℝ} {t : T} {m : ℕ} {u : ℝ}
    (C : StationaryCertificate S phase r CA t m u)
    (hCA : 0 ≤ CA) (hσ : 0 < S.sigma t)
    (hfirst : iteratedDeriv 1 (phase t m) 0 = (S.slope t m : ℂ))
    (hsecond : iteratedDeriv 2 (phase t m) 0 = (S.curvature t m : ℂ))
    (hcurv : S.sigma t ^ 2 / 2 ≤ S.curvature t m)
    (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hcompare : |S.curvature t m - S.sigma t ^ 2| ≤ A * ε * S.sigma t ^ 2) :
    |(stationaryShift S phase t m).re - S.slope t m / S.sigma t| ≤
      4 * CA * |S.slope t m| ^ 2 / S.sigma t ^ 3 +
        2 * A * ε * |S.slope t m| / S.sigma t := by
  have hb : 0 < S.curvature t m := by nlinarith [sq_pos_of_pos hσ]
  have happ := C.approximation
  rw [hfirst, hsecond, ← Complex.ofReal_div, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at happ
  have hr : |S.slope t m / S.curvature t m| ≤ 2 * |S.slope t m| / S.sigma t ^ 2 := by
    rw [abs_div, abs_of_pos hb]
    apply (div_le_div_iff₀ hb (sq_pos_of_pos hσ)).mpr
    have hh := mul_le_mul_of_nonneg_left hcurv (abs_nonneg (S.slope t m))
    nlinarith
  have happ₁ : S.sigma t * |u + S.slope t m / S.curvature t m| ≤
      4 * CA * |S.slope t m| ^ 2 / S.sigma t ^ 3 := by
    have hh := mul_le_mul_of_nonneg_left
      (happ.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hr 2) hCA)) hσ.le
    convert hh using 1; field_simp; ring
  have herr : |S.sigma t * (S.slope t m / S.curvature t m) - S.slope t m / S.sigma t| ≤
      2 * A * ε * |S.slope t m| / S.sigma t := by
    have he : S.sigma t * (S.slope t m / S.curvature t m) - S.slope t m / S.sigma t =
        S.slope t m * (S.sigma t ^ 2 - S.curvature t m) / (S.curvature t m * S.sigma t) := by field_simp
    rw [he, abs_div, abs_mul, abs_mul, abs_of_pos hb, abs_of_pos hσ,
      abs_sub_comm]
    apply (div_le_iff₀ (mul_pos hb hσ)).mpr
    have hh := mul_le_mul_of_nonneg_left hcompare (abs_nonneg (S.slope t m))
    have hh₂ := mul_le_mul_of_nonneg_left hcurv
      (show 0 ≤ 2 * A * ε * |S.slope t m| by positivity)
    have he₂ : (2 * A * ε * |S.slope t m| / S.sigma t) * (S.curvature t m * S.sigma t) =
        2 * A * ε * |S.slope t m| * S.curvature t m := by field_simp
    rw [he₂]
    nlinarith
  rw [C.normalized]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_im, neg_zero, mul_zero, sub_zero]
  have he : -S.sigma t * u - S.slope t m / S.sigma t =
      -(S.sigma t * (u + S.slope t m / S.curvature t m)) +
        (S.sigma t * (S.slope t m / S.curvature t m) - S.slope t m / S.sigma t) := by ring
  rw [he]
  have hh := abs_add_le (-(S.sigma t * (u + S.slope t m / S.curvature t m)))
    (S.sigma t * (S.slope t m / S.curvature t m) - S.slope t m / S.sigma t)
  rw [abs_neg, abs_mul, abs_of_pos hσ] at hh
  exact hh.trans (add_le_add happ₁ herr)

end CollisionTail
