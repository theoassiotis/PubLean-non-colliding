module
public import Bernoulli.PathRealization

/-! Tail-supremum monotonicity and the growing margin between the intrinsic
window and a unit-time birth oscillation. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology NNReal
namespace CollisionTail.ScaleData

theorem gamma_antitone_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∃ T₀ : T, ∀ s ≥ T₀, ∀ t ≥ s, S.gamma t ≤ S.gamma s := by
  let f := fun t => |reciprocalAverage S.spatial.rate (S.centre t) - S.cesaro.Λ|
  let g := fun t => S.sigma t ^ (-(1 / 2 : ℝ))
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa only [f, Function.comp_apply, sub_self, abs_zero] using ((S.cesaro.limit.comp (S.centre_tendsto hm)).sub_const S.cesaro.Λ).abs
  have hg : Tendsto g atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (S.sigma_tendsto hm)
  obtain ⟨Tf, hTf⟩ := eventually_atTop.mp (hf.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨Tg, hTg⟩ := eventually_atTop.mp (hg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨Tf ⊔ Tg, ?_⟩
  intro s hs t hst
  have hbf : BddAbove (f '' Ici s) := ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact (hTf u (le_sup_left.trans (hs.trans hu))).le⟩
  have hbg : BddAbove (g '' Ici s) := ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact (hTg u (le_sup_right.trans (hs.trans hu))).le⟩
  have hf' : tailSup f t ≤ tailSup f s := by
    apply csSup_le (show (f '' Ici t).Nonempty from ⟨f t, t, le_rfl, rfl⟩)
    rintro _ ⟨u, hu, rfl⟩
    exact le_csSup hbf ⟨u, hst.trans hu, rfl⟩
  have hg' : tailSup g t ≤ tailSup g s := by
    apply csSup_le (show (g '' Ici t).Nonempty from ⟨g t, t, le_rfl, rfl⟩)
    rintro _ ⟨u, hu, rfl⟩
    exact le_csSup hbg ⟨u, hst.trans hu, rfl⟩
  exact max_le_max hf' hg'

theorem gamma_mul_sigma_tendsto {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    Tendsto (fun t => S.gamma t * S.sigma t) atTop atTop := by
  have hh := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (S.sigma_tendsto hm)
  apply tendsto_atTop_mono' atTop _ hh
  filter_upwards [S.gamma_lower_eventually hm, S.sigma_pos_eventually hm] with t hg hσ
  have hp : S.sigma t ^ (-(1 / 2 : ℝ)) * S.sigma t = S.sigma t ^ (1 / 2 : ℝ) := by
    calc
      _ = S.sigma t ^ (-(1 / 2 : ℝ)) * S.sigma t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hσ]; norm_num
  simpa only [Function.comp_apply, hp] using mul_le_mul_of_nonneg_right hg hσ.le

end CollisionTail.ScaleData
namespace CollisionTail

theorem Spatial.centre_monotone (E : Spatial) (C : Cesaro E.rate) : Monotone (E.scales C).centre := by
  intro s t hst
  apply Nat.floor_mono
  dsimp [ScaleData.centreReal, Spatial.scales]
  exact add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hst) C.Λ_pos.le) le_rfl

theorem Spatial.sigma_sq (E : Spatial) (C : Cesaro E.rate) (t : ℝ≥0) :
    (E.scales C).sigma t ^ 2 = E.secondSum ((E.scales C).centre t) := by
  change Real.sqrt (E.secondSum ((E.scales C).centre t) - 0) ^ 2 = _
  rw [sub_zero]
  apply Real.sq_sqrt
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem Spatial.sigma_monotone (E : Spatial) (C : Cesaro E.rate) : Monotone (E.scales C).sigma := by
  intro s t hst
  have hc := E.centre_monotone C hst
  have hh := PrefixBounds.difference_of_le (fun k => (E.rate k)⁻¹ ^ 2) 0 (E.bounds.L⁻¹ ^ 2)
    (fun k => ⟨sq_nonneg _, pow_le_pow_left₀ (inv_nonneg.mpr (E.rate_pos k).le) (E.reciprocal_bounds k).2 2⟩)
    ((E.scales C).centre t) ((E.scales C).centre s) hc
  have hs : 0 ≤ (E.scales C).sigma s := Real.sqrt_nonneg _
  have ht : 0 ≤ (E.scales C).sigma t := Real.sqrt_nonneg _
  have he (k : ℕ) : PrefixBounds.sum (fun j => (E.rate j)⁻¹ ^ 2) k = E.secondSum k := rfl
  simp only [he] at hh
  rw [← E.sigma_sq C s, ← E.sigma_sq C t] at hh
  nlinarith [hh.1]

noncomputable def Spatial.unitCentreBound (E : Spatial) (C : Cesaro E.rate) : ℝ := C.Λ⁻¹ + 1
noncomputable def Spatial.unitVarianceBound (E : Spatial) (C : Cesaro E.rate) : ℝ :=
  E.bounds.L⁻¹ ^ 2 * E.unitCentreBound C

theorem Spatial.unit_centre_bound (E : Spatial) (C : Cesaro E.rate) (s q : ℝ≥0)
    (hsq : s ≤ q) (hunit : q ≤ s + 1) :
    0 ≤ ((E.scales C).centre q : ℝ) - ((E.scales C).centre s : ℝ) ∧
      ((E.scales C).centre q : ℝ) - ((E.scales C).centre s : ℝ) ≤ E.unitCentreBound C := by
  have hs := (E.scales C).centre_rounding s
  have hq := (E.scales C).centre_rounding q
  have hc := E.centre_monotone C hsq
  have htime : (q : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hunit
  have hdiv := div_le_div_of_nonneg_right (show (q : ℝ) - (s : ℝ) ≤ 1 by linarith) C.Λ_pos.le
  change |((E.scales C).centre s : ℝ) - (s : ℝ) / C.Λ| ≤ 1 / 2 at hs
  change |((E.scales C).centre q : ℝ) - (q : ℝ) / C.Λ| ≤ 1 / 2 at hq
  dsimp [unitCentreBound]
  have hcast : ((E.scales C).centre s : ℝ) ≤ ((E.scales C).centre q : ℝ) := by exact_mod_cast hc
  exact ⟨sub_nonneg.mpr hcast, by rw [abs_le] at hs hq; simp only [div_eq_mul_inv] at *; linarith⟩

theorem Spatial.unit_variance_bound (E : Spatial) (C : Cesaro E.rate) (s q : ℝ≥0)
    (hsq : s ≤ q) (hunit : q ≤ s + 1) :
    (E.scales C).sigma q ^ 2 ≤ (E.scales C).sigma s ^ 2 + E.unitVarianceBound C := by
  have hc := E.unit_centre_bound C s q hsq hunit
  have hh := PrefixBounds.difference_of_le (fun k => (E.rate k)⁻¹ ^ 2) 0 (E.bounds.L⁻¹ ^ 2)
    (fun k => ⟨sq_nonneg _, pow_le_pow_left₀ (inv_nonneg.mpr (E.rate_pos k).le) (E.reciprocal_bounds k).2 2⟩)
    ((E.scales C).centre q) ((E.scales C).centre s) (E.centre_monotone C hsq)
  have he (k : ℕ) : PrefixBounds.sum (fun j => (E.rate j)⁻¹ ^ 2) k = E.secondSum k := rfl
  simp only [he] at hh
  rw [← E.sigma_sq C s, ← E.sigma_sq C q] at hh
  have hm := mul_le_mul_of_nonneg_left hc.2 (sq_nonneg E.bounds.L⁻¹)
  dsimp [unitVarianceBound]
  linarith [hh.2]

end CollisionTail
