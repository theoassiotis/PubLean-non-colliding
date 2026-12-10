module
public import Bernoulli.StationaryRegimes
public import Bernoulli.StationaryMomentBound
public import Mathlib.Analysis.Complex.RealDeriv

/-! Exact endpoint increments and uniform ordering of the selected stationary
points. These are the deterministic ingredients of Proposition 3.6. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology NNReal
namespace CollisionTail

theorem Spatial.phaseJet_endpoint_succ (E : Spatial) (t : ℝ≥0) (m : ℕ) (w : ℂ) :
    E.phaseJet t (m + 1) 0 w = E.phaseJet t m 0 w + ((E.rate (m + 1) : ℂ) - w)⁻¹ := by
  simp only [phaseJet, LogPhase.jet, Nat.factorial_zero, Nat.cast_one, Nat.zero_add, pow_one,
    ite_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, one_mul,
    Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((E.rate k : ℂ) - w)⁻¹) (m + 1 + 1),
    Fin.sum_univ_eq_sum_range (fun k => ((E.rate k : ℂ) - w)⁻¹) (m + 1), Finset.sum_range_succ]
  ring

theorem Discrete.phaseJet_endpoint_succ (E : Discrete) (t m : ℕ) (w : ℂ) :
    E.phaseJet t (m + 1) 0 w = E.phaseJet t m 0 w + ((E.rate (m + 1) : ℂ) - w)⁻¹ := by
  simp only [phaseJet, LogPhase.jet, Nat.factorial_zero, Nat.cast_one, Nat.zero_add, pow_one,
    ite_true, Complex.ofReal_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, one_mul,
    Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((E.rate k : ℂ) - w)⁻¹) (m + 1 + 1),
    Fin.sum_univ_eq_sum_range (fun k => ((E.rate k : ℂ) - w)⁻¹) (m + 1), Finset.sum_range_succ]
  ring

theorem Spatial.phaseJet_endpoint_strictMono (E : Spatial) (t : ℝ≥0) (w : ℝ)
    (hw : |w| < E.bounds.Rminus) : StrictMono (fun m => (E.phaseJet t m 0 (w : ℂ)).re) := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [E.phaseJet_endpoint_succ, Complex.add_re]
  have hp : 0 < E.rate (m + 1) - w := by
    have h := E.rate_lower (m + 1)
    have hb := min_le_left E.bounds.L E.bounds.U⁻¹
    change E.bounds.Rminus ≤ E.bounds.L at hb
    linarith [le_abs_self w]
  have he : (((E.rate (m + 1) : ℂ) - (w : ℂ))⁻¹).re = (E.rate (m + 1) - w)⁻¹ := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [he]
  exact lt_add_of_pos_right _ (inv_pos.mpr hp)

theorem Discrete.phaseJet_endpoint_strictMono (E : Discrete) (t : ℕ) (w : ℝ)
    (hw : |w| < E.bounds.Rminus) : StrictMono (fun m => (E.phaseJet t m 0 (w : ℂ)).re) := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [E.phaseJet_endpoint_succ, Complex.add_re]
  have hp : 0 < E.rate (m + 1) - w := by
    have h := E.rate_lower (m + 1)
    have hb := min_le_left E.bounds.L E.bounds.U⁻¹
    change E.bounds.Rminus ≤ E.bounds.L at hb
    linarith [le_abs_self w]
  have he : (((E.rate (m + 1) : ℂ) - (w : ℂ))⁻¹).re = (E.rate (m + 1) - w)⁻¹ := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [he]
  exact lt_add_of_pos_right _ (inv_pos.mpr hp)

/-- Equation (227): a common real interval on which every endpoint-window
first derivative is strictly increasing, and contains its selected zero. -/
theorem PhaseFamily.ordering_interval {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {clock : T → ℝ} (F : PhaseFamily S clock)
    (P : PhaseProperties S F.phase) (A : StationaryProperties S F.phase)
    (hm : Tendsto S.mean atTop atTop) :
    ∃ r : ℝ, 0 < r ∧ r < S.spatial.bounds.Rtwo ∧ ∀ᶠ t in atTop,
      ∀ m, S.inWindow t m →
        (∃ u : ℝ, |u| < r ∧
          Stationary.selectedZero (iteratedDeriv 1 (F.phase t m)) = (u : ℂ) ∧
          F.jet t m 0 (u : ℂ) = 0) ∧
        StrictMonoOn (fun w : ℝ => (F.jet t m 0 (w : ℂ)).re) (Icc (-r) r) := by
  obtain ⟨C₁, C₂, M₁, M₂, Cw, _, _, _, _, hCw, _, _, _, hcurv⟩ := P.uniform_estimates
  let r := min (S.spatial.bounds.Rtwo / 2) (1 / (4 * Cw))
  have hr : 0 < r := lt_min (half_pos S.spatial.bounds.Rtwo_pos) (by positivity)
  have hrad : r < S.spatial.bounds.Rtwo :=
    (min_le_left _ _).trans_lt (half_lt_self S.spatial.bounds.Rtwo_pos)
  have hCr : Cw * r ≤ 1 / 4 := by
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hCw.le).trans_eq
    field_simp
  have hsmall := (S.sqrt_gamma_tendsto_zero hm).eventually
    (gt_mem_nhds (show 0 < 1 / (4 * Cw) by positivity))
  have hselected := A.selected_small_eventually hm r hr
  obtain ⟨rA, CA, _, _, _, hA⟩ := A
  refine ⟨r, hr, hrad, ?_⟩
  filter_upwards [hcurv, hsmall, S.sigma_pos_eventually hm,
    hselected,
    hA] with t hc hγ hσ hsel hcert m hwin
  have hin (w : ℝ) (hw : w ∈ Icc (-r) r) : (w : ℂ) ∈ ball 0 S.spatial.bounds.Rtwo := by
    rw [mem_ball_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hw).trans_lt hrad
  have hd (w : ℝ) (hw : w ∈ Icc (-r) r) :=
    (F.jet_derivative t m 0 (w : ℂ) (small_mem_large _ (hin w hw))).real_of_complex
  have hpos (w : ℝ) (hw : w ∈ Icc (-r) r) : 0 < (F.jet t m 1 (w : ℂ)).re := by
    have hb := hc m hwin (w : ℂ) (hin w hw)
    rw [F.iterated t m 1 (w : ℂ) (small_mem_large _ (hin w hw))] at hb
    have hre := (Complex.abs_re_le_norm _).trans hb
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs] at hre
    have hγ' : Cw * Real.sqrt (S.gamma t) ≤ 1 / 4 := by
      apply (mul_le_mul_of_nonneg_left hγ.le hCw.le).trans_eq
      field_simp
    have hwr := mul_le_mul_of_nonneg_left (abs_le.mpr hw) hCw.le
    have he : Cw * (Real.sqrt (S.gamma t) + |w|) ≤ 1 / 2 := by linarith
    have he' := mul_le_mul_of_nonneg_right he (sq_nonneg (S.sigma t))
    have hlo := (abs_le.mp hre).1
    nlinarith [sq_pos_of_pos hσ]
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu⟩ := hcert m hwin
    refine ⟨u, ?_, hu.selected, ?_⟩
    · simpa only [hu.selected, Complex.norm_real, Real.norm_eq_abs] using hsel m hwin
    · rw [← F.iterated t m 0 (u : ℂ) (small_mem_large _ (hin u (abs_le.mp
        (le_of_lt (by simpa only [hu.selected, Complex.norm_real, Real.norm_eq_abs] using hsel m hwin)))))]
      exact hu.critical
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun w hw => (hd w hw).continuousAt.continuousWithinAt
    · intro w hw
      rw [(hd w (interior_subset hw)).deriv]
      exact hpos w (interior_subset hw)

/-- Equations (228)--(229): positive spatial increments and strict convexity
give exact strict ordering, without subtracting asymptotic approximations. -/
theorem PhaseFamily.stationary_order_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {clock : T → ℝ} (F : PhaseFamily S clock)
    (P : PhaseProperties S F.phase) (A : StationaryProperties S F.phase)
    (hm : Tendsto S.mean atTop atTop)
    (hinc : ∀ t (w : ℝ), |w| < S.spatial.bounds.Rminus →
      StrictMono (fun m => (F.jet t m 0 (w : ℂ)).re)) :
    ∀ᶠ t in atTop, ∀ m n, S.inWindow t m → S.inWindow t n →
      ((stationaryShift S F.phase t m).re < (stationaryShift S F.phase t n).re ↔ m < n) := by
  obtain ⟨r, _, hr, ht⟩ := F.ordering_interval P A hm
  filter_upwards [ht, S.sigma_pos_eventually hm] with t ht hσ
  have himp (m n : ℕ) (hmw : S.inWindow t m) (hnw : S.inWindow t n) (hmn : m < n) :
      (stationaryShift S F.phase t m).re < (stationaryShift S F.phase t n).re := by
    obtain ⟨⟨u, hu, hsu, hzu⟩, hmono⟩ := ht m hmw
    obtain ⟨⟨v, hv, hsv, hzv⟩, _⟩ := ht n hnw
    have hvR : |v| < S.spatial.bounds.Rminus :=
      hv.trans (hr.trans (half_lt_self S.spatial.bounds.Rminus_pos))
    have hdiff := hinc t v hvR hmn
    change (F.jet t m 0 (v : ℂ)).re < (F.jet t n 0 (v : ℂ)).re at hdiff
    rw [hzv, Complex.zero_re] at hdiff
    have hvu : v < u := by
      by_contra h
      have hle := hmono.monotoneOn (abs_le.mp hu.le) (abs_le.mp hv.le) (le_of_not_gt h)
      change (F.jet t m 0 (u : ℂ)).re ≤ (F.jet t m 0 (v : ℂ)).re at hle
      rw [hzu, Complex.zero_re] at hle
      linarith
    simp only [stationaryShift, Stationary.normalized, hsu, hsv,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_lt_mul_of_neg_left hvu (neg_neg_of_pos hσ)
  intro m n hmw hnw
  constructor
  · intro h
    rcases lt_trichotomy m n with hmn | heq | hnm
    · exact hmn
    · subst n
      exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (himp n m hnw hmw hnm))
  · exact himp m n hmw hnw

end CollisionTail
