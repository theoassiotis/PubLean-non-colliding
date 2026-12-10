module
public import Bernoulli.LocalPrefactorEstimate

/-! Equation (145), uniformly in the endpoint, from the original contour
kernel and local Lipschitz control of the fixed polynomial prefactor. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail
namespace DecouplingModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : DecouplingModel T)

theorem exact_saddle_error (x : ℕ)
    (hheight : ∀ᶠ t in atTop, ∀ m, M.scales.inWindow t m →
      Real.exp (M.phase t m (saddle (M.phase t m) : ℂ)).re ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ m, M.scales.inWindow t m →
      ‖(M.probability t x m : ℂ) - rho M.scales.spatial.rate x (saddle (M.phase t m) : ℂ) * M.leading t m‖ ≤
        C / M.scales.sigma t ^ 2 := by
  obtain ⟨K, Q, r, θ, hK, hQ, hr, hr₁, hθ, hπ, hφr, hg⟩ :=
    decoupling_geometry M.saddle_properties M.splice_properties M.mean_tendsto
  let J := rhoLipschitzConstant M.scales.spatial.bounds.L M.scales.spatial.bounds.Rtwo x + 1
  have hJ : 0 < J := by
    dsimp [J]
    linarith [rhoLipschitzConstant_nonneg M.scales.spatial.bounds.L M.scales.spatial.bounds.Rtwo
      M.scales.spatial.bounds.L_pos M.scales.spatial.bounds.Rtwo_pos.le x]
  have hLip (z : ℂ) (hz : z ∈ closedBall 0 M.scales.spatial.bounds.Rtwo)
      (w : ℂ) (hw : w ∈ closedBall 0 M.scales.spatial.bounds.Rtwo) :
      ‖rho M.scales.spatial.rate x z - rho M.scales.spatial.rate x w‖ ≤ J * ‖z - w‖ := by
    have hh := rho_lipschitz_bound M.scales.spatial.rate M.scales.spatial.bounds.L M.scales.spatial.bounds.Rtwo
      M.scales.spatial.bounds.L_pos M.scales.spatial.bounds.Rtwo_pos.le
      (fun k => (M.scales.spatial.rate_lower k).le) x z w
      (by simpa only [mem_closedBall_iff_norm, sub_zero] using hz)
      (by simpa only [mem_closedBall_iff_norm, sub_zero] using hw)
    exact hh.trans (by dsimp [J]; nlinarith only [norm_nonneg (z - w)])
  let P := (1 + M.scales.spatial.bounds.Rtwo / M.scales.spatial.bounds.L) ^ x
  let A := J * (1 + K) ^ 2 * Saddle.absMoment 1 (1 / 4) + P * Saddle.localErrorConstant K Q 0
  let B := Saddle.tailConstant M.scales.spatial K θ x
  have hP : 0 ≤ P := by dsimp [P]; have := M.scales.spatial.bounds.Rtwo_pos; have := M.scales.spatial.bounds.L_pos; positivity
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (by have := Saddle.absMoment_nonneg 1 (1 / 4); positivity)
      (mul_nonneg hP (Saddle.localErrorConstant_nonneg K Q 0 hK.le hQ.le))
  have hB : 0 ≤ B := by
    dsimp [B, Saddle.tailConstant, Saddle.contourLength, Saddle.contourRadius]
    have := M.scales.spatial.bounds.L_pos
    have := M.scales.spatial.bounds.Rcircle_pos
    have := M.scales.spatial.bounds.Rtwo_pos
    have := Splice.phi_pos M.scales.spatial.bounds.Rcircle_pos hθ hπ
    positivity
  let C := 2 * (A / (M.scales.spatial.bounds.L * 2 * Real.pi) + B) + 1
  have hC : 0 < C := by dsimp [C]; have := M.scales.spatial.bounds.L_pos; positivity
  have hlim : ∀ᶠ b : ℝ in atTop, b * Real.exp (-b ^ (1 / 3 : ℝ) / 4) ≤ 1 := by
    have hh := (Saddle.tendsto_power_exp 1 (1 / 3) (1 / 4) (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hh] with b hb
    simpa only [Real.rpow_one, neg_mul, div_eq_mul_inv, one_mul, mul_neg, mul_comm] using hb.le
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg, hheight, M.saddle_properties.uniform_curvature_eventually M.mean_tendsto hlim,
    M.scales.sigma_pos_eventually M.mean_tendsto] with t hg hheight hexp hσ m hmwin
  obtain ⟨U, D, hδ, hδφ, hδQ⟩ := hg m hmwin
  let u := saddle (M.phase t m)
  let b := saddleCurvature (M.phase t m)
  let δ := phaseCutoff (M.phase t m)
  let H := Real.exp (M.phase t m (u : ℂ)).re / (M.scales.spatial.rate m * 2 * Real.pi)
  have hb : 0 < b := U.curvature_pos
  have hδr : δ ≤ r := hδφ.le.trans hφr
  have hu : (u : ℂ) ∈ closedBall 0 M.scales.spatial.bounds.Rtwo := by
    rw [mem_closedBall_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    linarith [U.small, abs_nonneg u]
  have hpre := Saddle.localIntegral_prefactor_error M.scales.spatial.rate m (M.phase t m)
    (rho M.scales.spatial.rate x) u δ b (J * (1 + K)) (1 + K) hδ.le hb
    (M.scales.spatial.rate_pos m) (by positivity) (by positivity) (rho_differentiable _ _).continuous
    (U.phase_continuousOn hδ.le hδr (M.small_holomorphic t m))
    (by
      intro a ha
      have hax : |a| ≤ δ := abs_le.mpr ha
      have hχ := (U.correction a (hax.trans hδr)).1
      have hcurve := U.image_small a (hax.trans hδr)
      have hl := hLip _ (closedBall_subset_closedBall (le_refl _) (ball_subset_closedBall hcurve)) _ hu
      have hd := LocalDescent.curve_distance (M.phase t m) u a K hK.le (hax.trans (hδr.trans hr₁)) hχ
      exact hl.trans ((mul_le_mul_of_nonneg_left hd hJ.le).trans_eq (by ring)))
    (by
      intro a ha
      have hax := (abs_le.mpr ha).trans hδr
      exact Saddle.velocity_norm_le _ _ _ _ hK.le (hax.trans hr₁) (U.correction a hax).2)
    (by
      intro a ha
      have hax : |a| ≤ δ := abs_le.mpr ha
      apply Saddle.gaussian_domination _ b Q a hb.le
      · exact (mul_le_mul_of_nonneg_left hax hQ.le).trans hδQ
      · exact U.remainder a (hax.trans hδr))
  change _ ≤ H * (J * (1 + K) * (1 + K) * Saddle.absMoment 1 (1 / 4)) * b⁻¹ at hpre
  have hzero := U.localMoment_error hK.le hQ.le hr₁ hδr hδQ (M.small_holomorphic t m) 0
  norm_num only [Nat.cast_zero, zero_add, neg_div, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_neg_one] at hzero
  change ‖Saddle.localMoment M.scales.spatial.rate m (M.phase t m) u δ 0 - M.leading t m‖ ≤
    H * Saddle.localErrorConstant K Q 0 * b⁻¹ at hzero
  have hrho : ‖rho M.scales.spatial.rate x (u : ℂ)‖ ≤ P :=
    Saddle.rho_norm_le _ _ _ M.scales.spatial.bounds.L_pos
      (fun k => (M.scales.spatial.rate_lower k).le) x _
      (by simpa only [mem_closedBall_iff_norm, sub_zero] using hu)
  have hrate := M.scales.spatial.rate_pos m
  have hHt : H ≤ 1 / (M.scales.spatial.bounds.L * 2 * Real.pi) := by
    apply (div_le_div_of_nonneg_right (hheight m hmwin) (by positivity : 0 ≤ M.scales.spatial.rate m * 2 * Real.pi)).trans
    exact one_div_le_one_div_of_le (by have := M.scales.spatial.bounds.L_pos; positivity)
      (by nlinarith [M.scales.spatial.rate_lower m, Real.pi_pos])
  have htail := Saddle.tailIntegral_bound M.scales.spatial m x (M.phase t m) u K θ δ _ (M.weight t m)
    hK.le U.small.le hθ hπ (hφr.trans hr₁) hδ.le hδφ.le
    (fun a ha => U.correction a ((abs_le.mpr ha).trans hφr))
    (U.complement_decay D hθ hπ hQ.le hδ hδφ hδr hδQ
      (M.analytic t m).contains_nonreal (M.weight_continuous t m _ θ D) (M.exp_phase t m))
  change ‖M.tail θ t x m‖ ≤ B * Real.exp ((M.phase t m (u : ℂ)).re - b ^ (1 / 3 : ℝ) / 4) at htail
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at htail
  rw [show -(b ^ (1 / 3 : ℝ) / 4) = -b ^ (1 / 3 : ℝ) / 4 by ring] at htail
  have hbe : Real.exp (-b ^ (1 / 3 : ℝ) / 4) ≤ b⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hb).mpr
    nlinarith only [hexp m hmwin]
  have ht : ‖M.tail θ t x m‖ ≤ B * b⁻¹ := by
    have h₁ := mul_le_mul (hheight m hmwin) hbe (Real.exp_pos _).le zero_le_one
    have h₂ := mul_le_mul_of_nonneg_left h₁ hB
    nlinarith only [htail, h₂]
  have hf := M.decomposition t m K Q r θ U D hθ hπ hδ.le hδφ.le hδr x
  have hid : (M.probability t x m : ℂ) - rho M.scales.spatial.rate x (u : ℂ) * M.leading t m =
      (Saddle.localIntegral M.scales.spatial.rate m (M.phase t m) u δ (rho M.scales.spatial.rate x) -
        rho M.scales.spatial.rate x (u : ℂ) * Saddle.localMoment M.scales.spatial.rate m (M.phase t m) u δ 0) +
      rho M.scales.spatial.rate x (u : ℂ) *
        (Saddle.localMoment M.scales.spatial.rate m (M.phase t m) u δ 0 - M.leading t m) + M.tail θ t x m := by
    rw [hf]; ring
  have hprod := mul_le_mul hrho hzero (norm_nonneg _) hP
  rw [← norm_mul] at hprod
  have hbound : ‖(M.probability t x m : ℂ) - rho M.scales.spatial.rate x (u : ℂ) * M.leading t m‖ ≤
      (A / (M.scales.spatial.bounds.L * 2 * Real.pi) + B) * b⁻¹ := by
    rw [hid]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    have h₁ := mul_le_mul_of_nonneg_right hHt (mul_nonneg hA (inv_nonneg.mpr hb.le))
    dsimp [A] at h₁ ⊢
    simp only [div_eq_mul_inv] at h₁ ⊢
    nlinarith only [hpre, hprod, ht, h₁]
  have hbinv : b⁻¹ ≤ 2 / M.scales.sigma t ^ 2 := by
    have hh := one_div_le_one_div_of_le (by positivity : 0 < M.scales.sigma t ^ 2 / 2) U.curvature_lower
    simpa only [one_div, inv_div, inv_inv] using hh
  have h₂ := mul_le_mul_of_nonneg_left hbinv
    (show 0 ≤ A / (M.scales.spatial.bounds.L * 2 * Real.pi) + B by have := M.scales.spatial.bounds.L_pos; positivity)
  change ‖(M.probability t x m : ℂ) - rho M.scales.spatial.rate x (u : ℂ) * M.leading t m‖ ≤ C / M.scales.sigma t ^ 2
  dsimp [C]
  simp only [div_eq_mul_inv] at hbound h₂ ⊢
  nlinarith only [hbound, h₂, inv_pos.mpr (sq_pos_of_pos hσ)]

end DecouplingModel
end CollisionTail
