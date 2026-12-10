module

public import Bernoulli.PhaseProperties

/-! Uniform nondegeneracy and small Newton displacements on the source window. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology

namespace CollisionTail.ScaleData

noncomputable def newtonError {T : Type} [Preorder T] (S : ScaleData T) (t : T) : ℝ :=
  2 * (S.spatial.bounds.L⁻¹ * (2 * S.upperConstant) + 2) * S.gap⁻¹ * Real.sqrt (S.gamma t) +
    3 * S.cesaro.Λ * (S.sigma t)⁻¹ ^ 2

theorem curvature_positive_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
      S.sigma t ^ 2 / 2 ≤ S.curvature t m ∧
      S.curvature t m ≤ 3 * S.sigma t ^ 2 / 2 ∧ 0 < S.curvature t m := by
  let A := S.spatial.bounds.L⁻¹ ^ 2
  have hA : 0 < A := sq_pos_of_pos (inv_pos.mpr S.spatial.bounds.L_pos)
  have hε : 0 < (2 * A)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) hA)
  have hsmall := (S.sqrt_gamma_tendsto_zero hm).eventually (gt_mem_nhds hε)
  filter_upwards [hsmall, S.sigma_sq_eventually hm, S.sigma_pos_eventually hm] with t ht hsq hσ m hmwin
  have hc := S.curvature_window t m hsq hmwin
  have hwidth : A * Real.sqrt (S.gamma t) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left ht.le hA.le
    have heq : A * (2 * A)⁻¹ = 1 / 2 := by field_simp
    rw [heq] at h
    exact h
  have hmul := mul_le_mul_of_nonneg_right hwidth (sq_nonneg (S.sigma t))
  have hh := abs_le.mp hc
  have hσsq : 0 < S.sigma t ^ 2 := sq_pos_of_pos hσ
  dsimp only [A] at hmul
  constructor
  · nlinarith [hh.1]
  constructor
  · nlinarith [hh.2]
  · nlinarith [hh.1]

theorem newtonError_nonneg {T : Type} [Preorder T] (S : ScaleData T) (t : T) :
    0 ≤ S.newtonError t := by
  have hU := S.upperConstant_pos
  have hgap := S.gap_pos
  have hL := S.spatial.bounds.L_pos
  have hΛ := S.cesaro.Λ_pos
  unfold newtonError
  positivity

/-- Uniform version of (83), sufficient to make the Newton displacement
arbitrarily small independently of the endpoint. -/
theorem newton_bound_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
      |S.slope t m / S.curvature t m| ≤ S.newtonError t := by
  let A := S.spatial.bounds.L⁻¹ * (2 * S.upperConstant) + 2
  have hA : 0 < A := by
    have hU := S.upperConstant_pos
    have hL := S.spatial.bounds.L_pos
    dsimp [A]
    positivity
  filter_upwards [S.curvature_positive_eventually hm, S.slope_window_eventually hm,
    S.centre_sigma_comparison hm, S.sigma_pos_eventually hm] with t hc hs hcomp hσ m hmwin
  obtain ⟨hlo, _, hb⟩ := hc m hmwin
  rw [abs_div, abs_of_pos hb]
  apply (div_le_iff₀ hb).mpr
  have hfirst := hs m hmwin
  have hscale := mul_le_mul_of_nonneg_left hcomp.2
    (show 0 ≤ A * Real.sqrt (S.gamma t) by positivity)
  have hδ := mul_le_mul_of_nonneg_left hlo (S.newtonError_nonneg t)
  have heq : S.newtonError t * (S.sigma t ^ 2 / 2) =
      A * S.gap⁻¹ * Real.sqrt (S.gamma t) * S.sigma t ^ 2 + 3 * S.cesaro.Λ / 2 := by
    dsimp [newtonError, A]
    field_simp [hσ.ne']
  rw [heq] at hδ
  nlinarith

theorem newtonError_tendsto_zero {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    Tendsto S.newtonError atTop (𝓝 0) := by
  have hγ := S.sqrt_gamma_tendsto_zero hm
  have hσ : Tendsto (fun t => (S.sigma t)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (S.sigma_tendsto hm)
  have h := (hγ.const_mul (2 * (S.spatial.bounds.L⁻¹ * (2 * S.upperConstant) + 2) * S.gap⁻¹)).add
    ((hσ.pow 2).const_mul (3 * S.cesaro.Λ))
  convert! h using 1
  simp

/-- The count in the finite analytic derivative bound is O(sigma^2) uniformly
throughout the endpoint window. -/
theorem count_sigma_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) (clock : T → ℝ)
    (a : ℝ) (ha : 0 < a) (hclock : ∀ t, a * clock t ≤ S.mean t) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
      (m : ℝ) + 1 + clock t ≤ M * S.sigma t ^ 2 := by
  let B := 3 + 2 * S.cesaro.Λ / a
  have hΛ := S.cesaro.Λ_pos
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨S.gap⁻¹ * B, mul_pos (inv_pos.mpr S.gap_pos) hB, ?_⟩
  filter_upwards [S.window_size_eventually hm clock a ha hclock,
    S.centre_sigma_comparison hm] with t ht hcomp m hmwin
  calc
    _ ≤ B * (S.centre t : ℝ) := ht m hmwin
    _ ≤ B * (S.gap⁻¹ * S.sigma t ^ 2) := mul_le_mul_of_nonneg_left hcomp.2 hB.le
    _ = _ := by ring

end CollisionTail.ScaleData
