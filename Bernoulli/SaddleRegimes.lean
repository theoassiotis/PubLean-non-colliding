module
public import Bernoulli.SaddleCutoff
public import Bernoulli.LocalDescentRegimes

/-! Cubic control and uniform curvature cutoffs for both actual phase families. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Filter
open scoped Topology NNReal
namespace CollisionTail

theorem Spatial.saddleProperties (E : Spatial) (C : Cesaro E.rate) :
    SaddleProperties (E.scales C) E.phase := by
  apply (E.phaseFamily C).saddleProperties (E.mean_tendsto C) 1 (by norm_num)
  · intro t
    simp only [one_mul, Spatial.scales, le_refl]
  · intro t m n x
    exact LogPhase.jet_im_ofReal (-(t : ℝ)) (fun k : Fin (m + 1) => E.rate k)
      (fun _ => -1) n x

theorem Discrete.saddleProperties (E : Discrete) (C : Cesaro E.rate) :
    SaddleProperties (E.scales C) E.phase := by
  apply (E.phaseFamily C).saddleProperties E.meanSum_tendsto
    (min E.bounds.L E.bounds.U⁻¹) (lt_min E.bounds.L_pos (inv_pos.mpr E.bounds.U_pos))
  · intro t
    simpa only [Discrete.scales, mul_comm] using E.meanSum_lower t
  · intro t m n x
    exact LogPhase.jet_im_ofReal 0
      (Sum.elim (fun k : Fin (m + 1) => E.rate k) (fun k : Fin t => E.temporalPole k))
      (Sum.elim (fun _ : Fin (m + 1) => -1) (fun k : Fin t => E.temporalWeight k)) n x

/-- The exact cutoff in Step 1, before eventual reality and positivity are used. -/
noncomputable def phaseCutoff (f : ℂ → ℂ) : ℝ :=
  ‖iteratedDeriv 2 f (Stationary.selectedZero (iteratedDeriv 1 f))‖ ^ (-(1 / 3 : ℝ))

theorem SaddleCertificate.cutoff_eq {T : Type} {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ}
    {t : T} {m : ℕ} {K Q r : ℝ} (C : SaddleCertificate S phase t m K Q r) :
    phaseCutoff (phase t m) = Saddle.cutoff (saddleCurvature (phase t m)) := by
  rw [phaseCutoff, C.real, C.curvature_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos C.curvature_pos]
  rfl

theorem SaddleProperties.cutoff_small_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ} (P : SaddleProperties S phase)
    (hm : Tendsto S.mean atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m → phaseCutoff (phase t m) < ε := by
  obtain ⟨_, _, _, _, _, _, _, hcert⟩ := P
  have hσ := S.sigma_tendsto hm
  have hV : Tendsto (fun t => S.sigma t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hσ |>.atTop_div_const (by norm_num)
  have hδ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hV
  have hsmall := hδ.eventually (gt_mem_nhds hε)
  filter_upwards [hcert, hsmall, S.sigma_pos_eventually hm] with t hc hδ hσ m hmwin
  have C := hc m hmwin
  rw [C.cutoff_eq]
  exact (Saddle.cutoff_le _ _ hσ C.curvature_lower).trans_lt hδ

end CollisionTail
