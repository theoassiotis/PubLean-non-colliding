module

public import Bernoulli.LocalDescentCurve
public import Bernoulli.StationaryPoint

/-! Proposition 2.8, assembled uniformly over the finite-time endpoint window. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Filter Set
open scoped Topology NNReal

namespace CollisionTail

/-- The complete local-curve conclusion, with the exact coefficient and the
sharp correction estimates (101), including their full parameter range. -/
structure LocalCurveCertificate (f : ℂ → ℂ) (u : ℂ) (M₁ M₂ ε : ℝ) : Prop where
  real : u = (u.re : ℂ)
  critical : iteratedDeriv 1 f u = 0
  descent : Descent.IsCurve (Ioo (-ε) ε) (ball u ε) f (LocalDescent.curve f u.re) 0
  base : LocalDescent.curve f u.re 0 = u
  coefficient_formula : ∀ n : ℕ, (LocalDescent.coefficient f u n : ℂ) =
    (-1 : ℂ) ^ (n + 1) / (2 * n + 1 : ℕ) *
      iteratedDeriv (2 * n + 1) f u / iteratedDeriv 2 f u
  correction_bounds : ∀ θ : ℝ, |θ| ≤ M₂⁻¹ →
    |LocalDescent.correction f u θ| ≤ 2 * M₁ * M₂ ^ 3 * |θ| ^ 2 ∧
    |deriv (LocalDescent.correction f u) θ| ≤ 2 * M₁ * M₂ ^ 3 * |θ|

/-- Endpoint-independent radius and threshold, with constants also satisfying
Proposition 2.3(iii), so (101) uses the same derivative-bound constants. -/
def LocalDescentProperties {T : Type} [Preorder T] (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) : Prop :=
  ∃ M₁ M₂ ε : ℝ, 0 < M₁ ∧ 1 ≤ M₂ ∧ 0 < ε ∧
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
      LocalCurveCertificate (phase t m)
        (Stationary.selectedZero (iteratedDeriv 1 (phase t m))) M₁ M₂ ε ∧
      (∀ n : ℕ, 1 ≤ n → ∀ w ∈ ball 0 S.spatial.bounds.Rtwo,
        ‖iteratedDeriv n (phase t m) w‖ ≤
          ((n - 1).factorial : ℝ) * M₁ * M₂ ^ n * S.sigma t ^ 2)

/-- All ingredients of Proposition 2.8 follow from the checked analytic
phase family, scale estimates, and stationary-point proposition. -/
theorem PhaseFamily.proposition_2_8 {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {clock : T → ℝ} (F : PhaseFamily S clock)
    (hm : Tendsto S.mean atTop atTop) (a : ℝ) (ha : 0 < a)
    (hclock : ∀ t, a * clock t ≤ S.mean t)
    (hreal : ∀ t m n (x : ℝ), (F.jet t m n (x : ℂ)).im = 0) :
    LocalDescentProperties S F.phase := by
  have P := F.proposition_2_4 hm a ha hclock (fun t m x => hreal t m 0 x)
  obtain ⟨M₁, hM₁, hcount⟩ := S.count_sigma_eventually hm clock a ha hclock
  obtain ⟨_, _, _, _, Cw, _, _, _, _, hCw, _, _, _, hcompare⟩ :=
    (F.proposition_2_3 hm a ha hclock).uniform_estimates
  let M₂ := S.spatial.bounds.derivativeBase
  have hM₂₁ : 1 ≤ M₂ := le_max_left _ _
  have hM₂ : 0 < M₂ := zero_lt_one.trans_le hM₂₁
  let R := S.spatial.bounds.Rtwo
  have hR : 0 < R := S.spatial.bounds.Rtwo_pos
  let K := 2 * M₁ * M₂ ^ 3
  let H := 2 * M₁ * M₂ ^ 3
  let B := H * (1 + K) ^ 3 + 2 * K ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hH : 0 < H := hK
  have hB : 0 < B := by dsimp [B]; positivity
  let ε := min (min 1 M₂⁻¹) (min (R / (4 * (1 + K))) (4 * B)⁻¹)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεM : ε ≤ M₂⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
  have hεR : (1 + K) * ε ≤ R / 4 := by
    have hε' : ε ≤ R / (4 * (1 + K)) := (min_le_right _ _).trans (min_le_left _ _)
    have hp : 0 < 4 * (1 + K) := by positivity
    have h := (le_div_iff₀ hp).mp hε'
    linarith
  have hεB : ε ≤ (4 * B)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  let δ := min (R / 4) (8 * Cw)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall := P.selected_small_eventually hm δ hδ
  have hγ := (S.sqrt_gamma_tendsto_zero hm).eventually
    (gt_mem_nhds (inv_pos.mpr (show 0 < 8 * Cw by positivity)))
  obtain ⟨_, _, _, _, _, hstationary⟩ := P
  refine ⟨M₁, M₂, ε, hM₁, hM₂₁, hε, ?_⟩
  filter_upwards [hcount, hcompare, hsmall, hγ, hstationary, S.sigma_pos_eventually hm]
    with t hct hcmp hsm hgam hst hσ m hmwin
  obtain ⟨u, hu⟩ := hst m hmwin
  have hun : |u| < δ := by
    simpa only [hu.selected, Complex.norm_real, Real.norm_eq_abs] using hsm m hmwin
  have huR : |u| < R / 4 := hun.trans_le (min_le_left _ _)
  have huC : (u : ℂ) ∈ ball 0 R := by
    rw [mem_ball_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hlarge := PhaseFamily.small_mem_large _ huC
  have hrealD (n : ℕ) : (iteratedDeriv (n + 1) (F.phase t m) (u : ℂ)).im = 0 := by
    rw [F.iterated t m n _ hlarge]
    exact hreal t m n u
  have hall (n : ℕ) (w : ℂ) (hw : w ∈ ball 0 R) :
      ‖F.jet t m n w‖ ≤ (n.factorial : ℝ) * M₁ * M₂ ^ (n + 1) * S.sigma t ^ 2 := by
    have hw' : ‖w‖ ≤ R :=
      (by simpa only [mem_ball_iff_norm, sub_zero] using hw : ‖w‖ < R).le
    have h := (F.norm_bound t m n w hw').trans
      (mul_le_mul_of_nonneg_left (hct m hmwin)
        (show 0 ≤ (n.factorial : ℝ) * M₂ ^ (n + 1) by positivity))
    convert h using 1
    ring
  have hiter (n : ℕ) (hn : 1 ≤ n) (w : ℂ) (hw : w ∈ ball 0 R) :
      ‖iteratedDeriv n (F.phase t m) w‖ ≤
        ((n - 1).factorial : ℝ) * M₁ * M₂ ^ n * S.sigma t ^ 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [F.iterated t m k w (PhaseFamily.small_mem_large _ hw)]
    simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one] using hall k w hw
  let b := (iteratedDeriv 2 (F.phase t m) (u : ℂ)).re
  have hbReal : F.jet t m 1 (u : ℂ) = (b : ℂ) := by
    rw [← F.iterated t m 1 _ hlarge]
    apply Complex.ext
    · rfl
    · exact hrealD 1
  have hbcmp := (Complex.abs_re_le_norm _).trans (hcmp m hmwin (u : ℂ) huC)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs] at hbcmp
  have hcu : Cw * |u| ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left (hun.le.trans (min_le_right _ _)) hCw.le
    have heq : Cw * (8 * Cw)⁻¹ = 1 / 8 := by field_simp
    rwa [heq] at h
  have hcg : Cw * Real.sqrt (S.gamma t) ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left hgam.le hCw.le
    have heq : Cw * (8 * Cw)⁻¹ = 1 / 8 := by field_simp
    rwa [heq] at h
  have hbabs : |b - S.sigma t ^ 2| ≤ S.sigma t ^ 2 / 4 := by
    have hh := mul_le_mul_of_nonneg_right (show Cw * (Real.sqrt (S.gamma t) + |u|) ≤ 1 / 4 by linarith)
      (sq_nonneg (S.sigma t))
    exact hbcmp.trans (by nlinarith)
  have hb : S.sigma t ^ 2 / 2 ≤ b := by have h := (abs_le.mp hbabs).1; nlinarith [sq_nonneg (S.sigma t)]
  have hb' : b ≤ 2 * S.sigma t ^ 2 := by have h := (abs_le.mp hbabs).2; nlinarith [sq_nonneg (S.sigma t)]
  have hV : 0 < S.sigma t ^ 2 := sq_pos_of_pos hσ
  have hχ (θ : ℝ) (hθ : |θ| ≤ M₂⁻¹) := LocalDescent.correction_bounds (F.phase t m) (u : ℂ)
    M₁ M₂ (S.sigma t ^ 2) hu.critical hM₁ hM₂ hV hb
    (fun n => by simpa only [Nat.add_sub_cancel] using hiter (2 * n + 1) (by omega) (u : ℂ) huC) θ hθ
  have hdescent : Descent.IsCurve (Ioo (-ε) ε) (ball (u : ℂ) ε) (F.phase t m)
      (LocalDescent.curve (F.phase t m) u) 0 := by
    apply LocalDescent.curve_isCurve (F.phase t m) (F.jet t m 0) (F.jet t m 1) (F.jet t m 2)
      u R K H (S.sigma t ^ 2) b ε hR hK.le hH.le hV hε hε₁ huR hεR hB hεB
      hu.critical (by rw [← F.iterated t m 0 _ hlarge]; exact hu.critical) hbReal hb hb'
      (F.holomorphic t m |>.mono (fun w hw => PhaseFamily.small_mem_large _ hw))
    · intro w hw
      have hd := (F.holomorphic t m w (PhaseFamily.small_mem_large _ hw)).differentiableAt
        (isOpen_ball.mem_nhds (PhaseFamily.small_mem_large _ hw))
      simpa only [← F.iterated t m 0 w (PhaseFamily.small_mem_large _ hw), Nat.zero_add, iteratedDeriv_one] using hd.hasDerivAt
    · exact fun w hw => F.jet_derivative t m 0 w (PhaseFamily.small_mem_large _ hw)
    · exact fun w hw => F.jet_derivative t m 1 w (PhaseFamily.small_mem_large _ hw)
    · intro w hw
      simpa [H] using hall 2 w hw
    · intro θ hθ
      exact (hχ θ (hθ.le.trans hεM)).1
    · intro θ hθ
      simpa only [(LocalDescent.correction_hasDerivAt (F.phase t m) (u : ℂ) θ).deriv]
        using (hχ θ (hθ.le.trans hεM)).2
  rw [hu.selected]
  refine ⟨?_, hiter⟩
  refine ⟨by simp, hu.critical, ?_, LocalDescent.curve_zero _ u hu.critical, ?_, hχ⟩
  · simpa only [Complex.ofReal_re] using hdescent
  · intro n
    exact LocalDescent.coefficient_complex _ _ n (hrealD (2 * n)) (hrealD 1)

end CollisionTail
