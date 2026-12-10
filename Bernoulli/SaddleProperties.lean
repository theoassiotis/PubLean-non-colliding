module
public import Bernoulli.SaddleTaylor
public import Bernoulli.LocalDescentProperties

/-! Uniform cubic Taylor control at the actual selected stationary points. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology
namespace CollisionTail

noncomputable def saddle (f : ℂ → ℂ) : ℝ := (Stationary.selectedZero (iteratedDeriv 1 f)).re
noncomputable def saddleCurvature (f : ℂ → ℂ) : ℝ := (iteratedDeriv 2 f (saddle f : ℂ)).re

structure SaddleCertificate {T : Type} (S : ScaleData T) (phase : T → ℕ → ℂ → ℂ)
    (t : T) (m : ℕ) (K Q r : ℝ) : Prop where
  real : Stationary.selectedZero (iteratedDeriv 1 (phase t m)) = (saddle (phase t m) : ℂ)
  critical : iteratedDeriv 1 (phase t m) (saddle (phase t m) : ℂ) = 0
  small : |saddle (phase t m)| < S.spatial.bounds.Rtwo / 4
  curvature_real : iteratedDeriv 2 (phase t m) (saddle (phase t m) : ℂ) = (saddleCurvature (phase t m) : ℂ)
  curvature_pos : 0 < saddleCurvature (phase t m)
  curvature_lower : S.sigma t ^ 2 / 2 ≤ saddleCurvature (phase t m)
  curvature_upper : saddleCurvature (phase t m) ≤ 2 * S.sigma t ^ 2
  correction : ∀ θ : ℝ, |θ| ≤ r →
    |LocalDescent.correction (phase t m) (saddle (phase t m) : ℂ) θ| ≤ K * |θ| ^ 2 ∧
    |LocalDescent.correctionSlope (phase t m) (saddle (phase t m) : ℂ) θ| ≤ K * |θ|
  image_small : ∀ θ : ℝ, |θ| ≤ r →
    LocalDescent.curve (phase t m) (saddle (phase t m)) θ ∈ ball 0 S.spatial.bounds.Rtwo
  remainder : ∀ θ : ℝ, |θ| ≤ r →
    ‖phase t m (LocalDescent.curve (phase t m) (saddle (phase t m)) θ) -
        phase t m (saddle (phase t m) : ℂ) + (saddleCurvature (phase t m) : ℂ) * (θ : ℂ) ^ 2 / 2‖ ≤
      Q * saddleCurvature (phase t m) * |θ| ^ 3

def SaddleProperties {T : Type} [Preorder T] (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) : Prop :=
  ∃ K Q r : ℝ, 0 < K ∧ 0 < Q ∧ 0 < r ∧ r ≤ 1 ∧
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m → SaddleCertificate S phase t m K Q r

theorem PhaseFamily.saddleProperties {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {clock : T → ℝ} (F : PhaseFamily S clock)
    (hm : Tendsto S.mean atTop atTop) (a : ℝ) (ha : 0 < a)
    (hclock : ∀ t, a * clock t ≤ S.mean t)
    (hreal : ∀ t m n (x : ℝ), (F.jet t m n (x : ℂ)).im = 0) :
    SaddleProperties S F.phase := by
  have P := F.proposition_2_4 hm a ha hclock (fun t m x => hreal t m 0 x)
  obtain ⟨M₁, M₂, ε, hM₁, hM₂one, _, hlocal⟩ := F.proposition_2_8 hm a ha hclock hreal
  obtain ⟨_, _, _, _, Cw, _, _, _, _, hCw, _, _, _, hcompare⟩ :=
    (F.proposition_2_3 hm a ha hclock).uniform_estimates
  have hM₂ : 0 < M₂ := zero_lt_one.trans_le hM₂one
  let R := S.spatial.bounds.Rtwo
  have hR : 0 < R := S.spatial.bounds.Rtwo_pos
  let K := 2 * M₁ * M₂ ^ 3
  let A := 1 + K
  let H := 4 * M₁ * M₂ ^ 3
  let Q := H * A ^ 3 + K + K ^ 2 / 2
  let r := min (min 1 M₂⁻¹) (R / (4 * A))
  have hK : 0 < K := by dsimp [K]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrM : r ≤ M₂⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
  have hAr : A * r ≤ R / 4 := by
    have hrr : r ≤ R / (4 * A) := min_le_right _ _
    have hh := (le_div_iff₀ (show 0 < 4 * A by positivity)).mp hrr
    linarith
  let δ := min (R / 4) (8 * Cw)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall := P.selected_small_eventually hm δ hδ
  have hγ := (S.sqrt_gamma_tendsto_zero hm).eventually
    (gt_mem_nhds (inv_pos.mpr (show 0 < 8 * Cw by positivity)))
  refine ⟨K, Q, r, hK, hQ, hr, hr₁, ?_⟩
  filter_upwards [hlocal, hcompare, hsmall, hγ, S.sigma_pos_eventually hm]
    with t hl hc hs hγ hσ m hmwin
  obtain ⟨C, hder⟩ := hl m hmwin
  let u := saddle (F.phase t m)
  let b := saddleCurvature (F.phase t m)
  have hsel : Stationary.selectedZero (iteratedDeriv 1 (F.phase t m)) = (u : ℂ) := C.real
  have huδ : |u| < δ := by simpa only [hsel, Complex.norm_real, Real.norm_eq_abs] using hs m hmwin
  have hu : |u| < R / 4 := huδ.trans_le (min_le_left _ _)
  have huR : (u : ℂ) ∈ ball 0 R := by
    rw [mem_ball_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hul := PhaseFamily.small_mem_large _ huR
  have hbReal : iteratedDeriv 2 (F.phase t m) (u : ℂ) = (b : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [F.iterated t m 1 _ hul]
      exact hreal t m 1 u
  have hcu : Cw * |u| ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left (huδ.le.trans (min_le_right _ _)) hCw.le
    have heq : Cw * (8 * Cw)⁻¹ = 1 / 8 := by field_simp
    rwa [heq] at h
  have hcg : Cw * Real.sqrt (S.gamma t) ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left hγ.le hCw.le
    have heq : Cw * (8 * Cw)⁻¹ = 1 / 8 := by field_simp
    rwa [heq] at h
  have hbcmp := (Complex.abs_re_le_norm _).trans (hc m hmwin (u : ℂ) huR)
  rw [hbReal] at hbcmp
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re] at hbcmp
  have hbabs : |b - S.sigma t ^ 2| ≤ S.sigma t ^ 2 / 4 := by
    have hh := mul_le_mul_of_nonneg_right
      (show Cw * (Real.sqrt (S.gamma t) + |u|) ≤ 1 / 4 by linarith only [hcu, hcg])
      (sq_nonneg (S.sigma t))
    exact hbcmp.trans (hh.trans_eq (by ring))
  have hb : S.sigma t ^ 2 / 2 ≤ b := by
    linarith only [(abs_le.mp hbabs).1, sq_nonneg (S.sigma t)]
  have hb' : b ≤ 2 * S.sigma t ^ 2 := by
    linarith only [(abs_le.mp hbabs).2, sq_nonneg (S.sigma t)]
  have hbpos : 0 < b := (half_pos (sq_pos_of_pos hσ)).trans_le hb
  have hcrit : iteratedDeriv 1 (F.phase t m) (u : ℂ) = 0 := by
    simpa only [hsel] using C.critical
  have hχ (θ : ℝ) (hθ : |θ| ≤ r) :
      |LocalDescent.correction (F.phase t m) (u : ℂ) θ| ≤ K * |θ| ^ 2 ∧
      |LocalDescent.correctionSlope (F.phase t m) (u : ℂ) θ| ≤ K * |θ| := by
    have hh := C.correction_bounds θ (hθ.trans hrM)
    rw [hsel] at hh
    simpa only [(LocalDescent.correction_hasDerivAt (F.phase t m) (u : ℂ) θ).deriv] using hh
  have hD (θ : ℝ) (hθ : |θ| ≤ r) :
      closedBall (u : ℂ) ‖LocalDescent.curve (F.phase t m) u θ - (u : ℂ)‖ ⊆ ball 0 R := by
    intro w hw
    have hwn : ‖w - (u : ℂ)‖ ≤ ‖LocalDescent.curve (F.phase t m) u θ - (u : ℂ)‖ := mem_closedBall_iff_norm.mp hw
    have hdist := LocalDescent.curve_distance (F.phase t m) u θ K hK.le (hθ.trans hr₁) (hχ θ hθ).1
    have hdist' : ‖LocalDescent.curve (F.phase t m) u θ - (u : ℂ)‖ ≤ A * |θ| := hdist
    have hh := mul_le_mul_of_nonneg_left hθ hA.le
    have ht := norm_add_le (w - (u : ℂ)) (u : ℂ)
    simp only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at ht
    rw [mem_ball_iff_norm, sub_zero]
    linarith only [hwn, hdist', hh, ht, hAr, hu, hR]
  refine ⟨hsel, hcrit, hu, hbReal, hbpos, hb, hb', hχ, ?_, ?_⟩
  · intro θ hθ
    exact hD θ hθ (mem_closedBall_iff_norm.mpr le_rfl)
  intro θ hθ
  have hthird (w : ℂ) (hw : w ∈ ball 0 R) : ‖F.jet t m 2 w‖ ≤ H * b := by
    have hh := hder 3 (by norm_num) w hw
    rw [F.iterated t m 2 w (PhaseFamily.small_mem_large _ hw)] at hh
    norm_num at hh
    have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ H by positivity)
    dsimp only [H] at hm ⊢
    nlinarith only [hh, hm]
  have hdf (w : ℂ) (hw : w ∈ ball 0 R) : HasDerivAt (F.phase t m) (F.jet t m 0 w) w := by
    have hd := (F.holomorphic t m w (PhaseFamily.small_mem_large _ hw)).differentiableAt
      (isOpen_ball.mem_nhds (PhaseFamily.small_mem_large _ hw))
    simpa only [← F.iterated t m 0 w (PhaseFamily.small_mem_large _ hw), Nat.zero_add, iteratedDeriv_one] using hd.hasDerivAt
  have hh := Saddle.curve_remainder (F.phase t m) (F.jet t m 0) (F.jet t m 1) (F.jet t m 2)
    u θ K (H * b) b (ball 0 R) hK.le (by positivity) hbpos.le (hθ.trans hr₁) (hχ θ hθ).1 (hD θ hθ) hdf
    (fun w hw => F.jet_derivative t m 0 w (PhaseFamily.small_mem_large _ hw))
    (fun w hw => F.jet_derivative t m 1 w (PhaseFamily.small_mem_large _ hw)) hthird
    (by rw [← F.iterated t m 0 _ hul]; exact hcrit)
    (by rw [← F.iterated t m 1 _ hul]; exact hbReal)
  convert hh using 1
  dsimp [Q, A]
  ring

end CollisionTail
