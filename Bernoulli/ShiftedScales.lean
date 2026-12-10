module
public import Bernoulli.Corollary121Paper

/-! Absolute-time shifted environments and deterministic scales. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace CollisionTail

/-- A temporal shift preserves every uniform structural bound. -/
noncomputable def Discrete.shift (E : Discrete) (r : ℕ) : Discrete where
  toSpatial := E.toSpatial
  alpha := fun n => E.alpha (r + n)
  beta := fun n => E.beta (r + n)
  geometric := fun n => E.geometric (r + n)
  alpha_inv_lower := fun n => E.alpha_inv_lower (r + n)
  alpha_inv_upper := fun n => E.alpha_inv_upper (r + n)
  beta_lower := fun n => E.beta_lower (r + n)
  beta_upper := fun n => E.beta_upper (r + n)

noncomputable def ScaleData.reindex {T U : Type} (S : ScaleData T) (f : U → T) : ScaleData U where
  spatial := S.spatial
  cesaro := S.cesaro
  mean := fun u => S.mean (f u)
  correction := fun u => S.correction (f u)
  mean_nonneg := fun u => S.mean_nonneg (f u)
  correction_lower := fun u => S.correction_lower (f u)
  correction_upper := fun u => S.correction_upper (f u)

noncomputable def Spatial.shiftedScales (E : Spatial) (C : Cesaro E.rate) (r : ℝ≥0) : ScaleData ℝ≥0 :=
  (E.scales C).reindex (fun s => s - r)

noncomputable def Discrete.shiftedScales (E : Discrete) (C : Cesaro E.rate) (r : ℕ) : ScaleData ℕ :=
  ((E.shift r).scales C).reindex (fun s => s - r)

theorem nat_sub_image_Ici (r s : ℕ) : (fun n : ℕ => n - r) '' Ici s = Ici (s - r) := by
  ext n
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact Nat.sub_le_sub_right hm r
  · intro hn
    change s - r ≤ n at hn
    refine ⟨n + r, ?_, ?_⟩
    · change s ≤ n + r; omega
    · change n + r - r = n; omega

theorem nnreal_sub_image_Ici (r s : ℝ≥0) : (fun u : ℝ≥0 => u - r) '' Ici s = Ici (s - r) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    change s ≤ v at hv
    change s - r ≤ v - r
    exact tsub_le_tsub_right hv r
  · intro hu
    change s - r ≤ u at hu
    refine ⟨u + r, ?_, ?_⟩
    · change s ≤ u + r
      exact tsub_le_iff_right.mp hu
    · change u + r - r = u
      exact add_tsub_cancel_right u r

theorem ScaleData.gamma_reindex {T U : Type} [Preorder T] [Preorder U]
    (S : ScaleData T) (f : U → T) (u : U) (hf : f '' Ici u = Ici (f u)) :
    (S.reindex f).gamma u = S.gamma (f u) := by
  unfold ScaleData.gamma ScaleData.tailSup
  change max (sSup ((fun t => |reciprocalAverage S.spatial.rate (S.centre t) - S.cesaro.Λ|) ∘ f '' Ici u))
    (sSup ((fun t => S.sigma t ^ (-(1 / 2 : ℝ))) ∘ f '' Ici u)) = _
  simp only [Set.image_comp, hf]

theorem Discrete.shift_meanSum (E : Discrete) (r n : ℕ) :
    (E.shift r).meanSum n = E.meanSum (r + n) - E.meanSum r := by
  unfold meanSum
  rw [Finset.sum_range_add]
  simp only [meanIncrement, shift]
  ring

theorem Discrete.shift_correctionSum (E : Discrete) (r n : ℕ) :
    (E.shift r).correctionSum n = E.correctionSum (r + n) - E.correctionSum r := by
  unfold correctionSum
  rw [Finset.sum_range_add]
  simp only [varianceIncrement, shift]
  ring

theorem Discrete.shifted_mean (E : Discrete) (C : Cesaro E.rate) (r s : ℕ) (hrs : r ≤ s) :
    (E.shiftedScales C r).mean s = E.meanSum s - E.meanSum r := by
  change (E.shift r).meanSum (s - r) = _
  rw [E.shift_meanSum, Nat.add_sub_of_le hrs]

theorem Discrete.shifted_correction (E : Discrete) (C : Cesaro E.rate) (r s : ℕ) (hrs : r ≤ s) :
    (E.shiftedScales C r).correction s = E.correctionSum s - E.correctionSum r := by
  change (E.shift r).correctionSum (s - r) = _
  rw [E.shift_correctionSum, Nat.add_sub_of_le hrs]

theorem Spatial.shifted_mean_tendsto (E : Spatial) (C : Cesaro E.rate) (r : ℝ≥0) :
    Tendsto (E.shiftedScales C r).mean atTop atTop := by
  apply (E.mean_tendsto C).comp
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b + r)] with s hs
  exact le_tsub_of_add_le_right hs

theorem Discrete.shifted_mean_tendsto (E : Discrete) (C : Cesaro E.rate) (r : ℕ) :
    Tendsto (E.shiftedScales C r).mean atTop atTop := by
  apply (E.shift r).meanSum_tendsto.comp
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b + r)] with s hs
  exact le_tsub_of_add_le_right hs

theorem Spatial.shifted_gamma (E : Spatial) (C : Cesaro E.rate) (r s : ℝ≥0) :
    (E.shiftedScales C r).gamma s = (E.scales C).gamma (s - r) :=
  (E.scales C).gamma_reindex _ s (nnreal_sub_image_Ici r s)

theorem Discrete.shifted_gamma (E : Discrete) (C : Cesaro E.rate) (r s : ℕ) :
    (E.shiftedScales C r).gamma s = ((E.shift r).scales C).gamma (s - r) :=
  ((E.shift r).scales C).gamma_reindex _ s (nat_sub_image_Ici r s)

end CollisionTail
