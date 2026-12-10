module
public import Bernoulli.MomentNormalization

/-! The common-threshold decoupling estimate (108), with the coefficient
defined by the actual local contour integral (112). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology
namespace CollisionTail

noncomputable def decouplingExponent : ℝ := Saddle.decayConstant / 2
theorem decouplingExponent_pos : 0 < decouplingExponent := half_pos Saddle.decayConstant_pos

noncomputable def decouplingConstant (E : Spatial) (K θ : ℝ) (x : ℕ) : ℝ :=
  2 * Real.sqrt (2 * Real.pi) * E.bounds.B₁ * Saddle.tailConstant E K θ x

theorem DecouplingModel.tail_relative_bound {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (t : T) (m : ℕ) (K Q r θ : ℝ)
    (C : SaddleCertificate M.scales M.phase t m K Q r)
    (D : SpliceCertificate M.scales.spatial M.domain (M.phase t m) (saddle (M.phase t m)) θ)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hr₁ : r ≤ 1) (hθ : 0 < θ) (hπ : θ < Real.pi)
    (hφr : Splice.phi M.scales.spatial.bounds.Rcircle θ ≤ r)
    (hδ : 0 < phaseCutoff (M.phase t m))
    (hδφ : phaseCutoff (M.phase t m) < Splice.phi M.scales.spatial.bounds.Rcircle θ)
    (hδQ : Q * phaseCutoff (M.phase t m) ≤ 1 / 4) (x : ℕ) :
    ‖M.tail θ t x m‖ ≤
      (M.scales.spatial.bounds.B₁ * Real.sqrt (2 * Real.pi) * Saddle.tailConstant M.scales.spatial K θ x *
        (saddleCurvature (M.phase t m)) ^ (1 / 2 : ℝ) *
        Real.exp (-(saddleCurvature (M.phase t m)) ^ (1 / 3 : ℝ) / 4)) * ‖M.leading t m‖ := by
  have hdec := C.complement_decay D hθ hπ hQ hδ hδφ (hδφ.le.trans hφr) hδQ
    (M.analytic t m).contains_nonreal (M.weight_continuous t m _ θ D) (M.exp_phase t m)
  have hh := Saddle.tailIntegral_bound M.scales.spatial m x (M.phase t m) _ K θ _ _ (M.weight t m)
    hK C.small.le hθ hπ (hφr.trans hr₁) hδ.le hδφ.le
    (fun y hy => C.correction y ((abs_le.mpr hy).trans hφr)) hdec
  change ‖M.tail θ t x m‖ ≤ _ at hh
  rw [Real.exp_sub] at hh
  have he := Saddle.gaussian_scale_identity M.scales.spatial.rate m (M.phase t m)
    (saddle (M.phase t m)) _ C.curvature_pos (M.scales.spatial.rate_pos m)
  change Real.exp _ = _ * ‖M.leading t m‖ at he
  rw [he, div_eq_mul_inv, ← Real.exp_neg] at hh
  have hconst : 0 ≤ Saddle.tailConstant M.scales.spatial K θ x := by
    dsimp [Saddle.tailConstant, Saddle.contourLength, Saddle.contourRadius]
    have hL := M.scales.spatial.bounds.L_pos
    have hR := M.scales.spatial.bounds.Rcircle_pos
    have hRtwo := M.scales.spatial.bounds.Rtwo_pos
    have hφ := D.phi_pos
    positivity
  have hb := C.curvature_pos
  have hrate := mul_le_mul_of_nonneg_right (M.scales.spatial.rate_upper m).le
    (show 0 ≤ Real.sqrt (2 * Real.pi) * Saddle.tailConstant M.scales.spatial K θ x *
        (saddleCurvature (M.phase t m)) ^ (1 / 2 : ℝ) *
        Real.exp (-(saddleCurvature (M.phase t m)) ^ (1 / 3 : ℝ) / 4) * ‖M.leading t m‖ by positivity)
  apply hh.trans
  convert hrate using 1 <;> ring_nf

theorem DecouplingModel.decoupling_estimate {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < Real.pi ∧
      ∀ᶠ t in atTop, ∀ m : ℕ, M.scales.inWindow t m →
        0 < M.probability t 0 m ∧
        ‖M.leading t m‖ / 2 ≤ M.probability t 0 m ∧
        ∀ x : ℕ,
          ‖(M.probability t x m : ℂ) / (M.probability t 0 m : ℂ) -
            ∑ n ∈ Finset.range (x + 1), iteratedDeriv n (rho M.scales.spatial.rate x)
              (saddle (M.phase t m) : ℂ) / (n.factorial : ℂ) * M.eta t m n‖ ≤
            decouplingConstant M.scales.spatial K θ x *
              Real.exp (-decouplingExponent * M.scales.sigma t ^ (2 / 3 : ℝ)) := by
  obtain ⟨K, Q, r, θ, hK, hQ, hr, hr₁, hθ, hπ, hφr, hg⟩ :=
    decoupling_geometry M.saddle_properties M.splice_properties M.mean_tendsto
  let Cg := Real.sqrt (2 * Real.pi)
  let D₀ := Saddle.localErrorConstant K Q 0 / Cg
  let B₀ := M.scales.spatial.bounds.B₁ * Cg * Saddle.tailConstant M.scales.spatial K θ 0
  have hjlim : Tendsto (fun b : ℝ => D₀ * b ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul D₀
  have helim : Tendsto (fun b : ℝ => B₀ * (b ^ (1 / 2 : ℝ) * Real.exp (-b ^ (1 / 3 : ℝ) / 4))) atTop (𝓝 0) := by
    have hh := (Saddle.tendsto_power_exp (1 / 2) (1 / 3) (1 / 4) (by norm_num) (by norm_num)).const_mul B₀
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards with b
    congr 3; ring
  have hj := M.saddle_properties.uniform_curvature_eventually M.mean_tendsto
    (hjlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  have he := M.saddle_properties.uniform_curvature_eventually M.mean_tendsto
    (helim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  have habs := M.saddle_properties.uniform_curvature_eventually M.mean_tendsto Saddle.sqrt_exp_absorption
  refine ⟨K, θ, hK, hθ, hπ, ?_⟩
  filter_upwards [hg, hj, he, habs, M.scales.sigma_pos_eventually M.mean_tendsto]
    with t hg hj he habs hσ m hmwin
  obtain ⟨C, D, hδ, hδφ, hδQ⟩ := hg m hmwin
  let b := saddleCurvature (M.phase t m)
  have hb : 0 < b := C.curvature_pos
  have hδr := hδφ.le.trans hφr
  have hL := M.leading_pos t m C.curvature_pos
  have hlocal := M.local_relative_error t m K Q r C hK.le hQ.le hr₁ hδr hδQ 0
  have hlocal' : ‖Saddle.localMoment M.scales.spatial.rate m (M.phase t m) (saddle (M.phase t m))
      (phaseCutoff (M.phase t m)) 0 - M.leading t m‖ ≤ ‖M.leading t m‖ / 4 := by
    have hh := mul_le_mul_of_nonneg_right (hj m hmwin).le hL.le
    exact hlocal.trans (by dsimp [D₀, Cg] at hh; norm_num only [Nat.cast_zero, zero_add] at hlocal ⊢; nlinarith [hh])
  have htail₀ := M.tail_relative_bound t m K Q r θ C D hK.le hQ.le hr₁ hθ hπ hφr hδ hδφ hδQ 0
  have htail₀' : ‖M.tail θ t 0 m‖ ≤ ‖M.leading t m‖ / 4 := by
    have hh := mul_le_mul_of_nonneg_right (he m hmwin).le hL.le
    exact htail₀.trans (by dsimp [B₀, Cg] at hh; nlinarith [hh])
  have hfull := M.decomposition t m K Q r θ C D hθ hπ hδ.le hδφ.le hδr 0
  change (M.probability t 0 m : ℂ) = Saddle.localMoment M.scales.spatial.rate m (M.phase t m)
    (saddle (M.phase t m)) (phaseCutoff (M.phase t m)) 0 + M.tail θ t 0 m at hfull
  have hn := Saddle.denominator_lower _ _ _ _ hfull hlocal' htail₀'
  have hpn : ‖(M.probability t 0 m : ℂ)‖ = M.probability t 0 m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (M.probability_nonneg t 0 m)]
  have hp : 0 < M.probability t 0 m := by rw [hpn] at hn; linarith [hn.2.1]
  refine ⟨hp, by simpa only [hpn] using hn.2.1, ?_⟩
  intro x
  rw [M.expansion_identity t m K Q r θ C D hθ hπ hδ.le hδφ.le hδr hp.ne' x, norm_div, hpn]
  have ht := M.tail_relative_bound t m K Q r θ C D hK.le hQ.le hr₁ hθ hπ hφr hδ hδφ hδQ x
  have hcx : 0 ≤ decouplingConstant M.scales.spatial K θ x := by
    dsimp [decouplingConstant, Saddle.tailConstant, Saddle.contourLength, Saddle.contourRadius]
    have hL := M.scales.spatial.bounds.L_pos
    have hB := M.scales.spatial.bounds.B₁_pos
    have hR := M.scales.spatial.bounds.Rcircle_pos
    have hRtwo := M.scales.spatial.bounds.Rtwo_pos
    have hφ := D.phi_pos
    positivity
  have hratio : ‖M.tail θ t x m‖ / M.probability t 0 m ≤
      decouplingConstant M.scales.spatial K θ x *
        (b ^ (1 / 2 : ℝ) * Real.exp (-b ^ (1 / 3 : ℝ) / 4)) := by
    apply (div_le_iff₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_left (show ‖M.leading t m‖ / 2 ≤ M.probability t 0 m by simpa only [hpn] using hn.2.1)
      (show 0 ≤ decouplingConstant M.scales.spatial K θ x *
        (b ^ (1 / 2 : ℝ) * Real.exp (-b ^ (1 / 3 : ℝ) / 4)) by positivity)
    dsimp [decouplingConstant] at hh ⊢
    nlinarith [ht]
  have hcurv := Saddle.curvature_decay b (M.scales.sigma t) hσ C.curvature_lower
  have hexp : Real.exp (-b ^ (1 / 3 : ℝ) / 8) ≤
      Real.exp (-decouplingExponent * M.scales.sigma t ^ (2 / 3 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    dsimp [decouplingExponent]
    linarith
  exact hratio.trans (mul_le_mul_of_nonneg_left ((habs m hmwin).trans hexp) hcx)

end CollisionTail
