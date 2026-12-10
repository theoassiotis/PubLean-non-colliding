module
public import Bernoulli.GaussianCollisionConstant

/-! The collision tail reduced to the Gaussian--Vandermonde integral.
This is an unconditional consequence of the checked Proposition 3.10. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous MeasureTheory Filter
open scoped NNReal Topology
namespace CollisionTail

@[simp] theorem Spatial.karlinMcGregorModel_scales (E : Spatial) (C : Cesaro E.rate) :
    (E.karlinMcGregorModel C).scales = E.scales C := rfl

@[simp] theorem Discrete.karlinMcGregorModel_scales (E : Discrete) (C : Cesaro E.rate) :
    (E.karlinMcGregorModel C).scales = E.scales C := rfl

@[simp] theorem Spatial.scales_rate (E : Spatial) (C : Cesaro E.rate) :
    (E.scales C).spatial.rate = E.rate := rfl

@[simp] theorem Discrete.scales_rate (E : Discrete) (C : Cesaro E.rate) :
    (E.scales C).spatial.rate = E.rate := rfl

namespace KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : KarlinMcGregorModel T)

noncomputable def killedMass {N : ℕ} (t : T) (x : Fin N → ℕ) : ℝ :=
  ∑' y, M.killed t x y

theorem killedExpectationReal_one {N : ℕ}
    (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N)) (t : T) (x : Fin N → ℕ) :
    M.killedExpectationReal V t x (fun _ => 1) = M.killedMass t x := by
  rw [M.killedExpectationReal_eq_sum V t x (fun _ => 1) 1 (fun _ => by norm_num)]
  simp only [mul_one, killedMass]

theorem killedMass_normalized_error [NoMaxOrder T] {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : T, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < M.scales.sigma t ∧
      |M.killedMass t x /
        (h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ))) -
        gaussianCollisionConstant N| ≤ K * M.scales.psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := M.proposition_3_10_real_with
    (stationaryVector M.scales M.family.phase) (Filter.Eventually.of_forall (fun _ _ _ => rfl))
    x hx (fun _ => 1) 1 0 (by norm_num) (fun _ => by norm_num) (LipschitzWith.const 1)
  refine ⟨T₀, K, hK, fun t hT => ?_⟩
  simpa only [M.killedExpectationReal_one, gaussianCollisionConstant] using ht t hT

theorem collision_tail_integral [NoMaxOrder T] {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : T, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < M.scales.sigma t ∧
      |M.killedMass t x - gaussianCollisionConstant N * h M.scales.spatial.rate x *
        M.scales.sigma t ^ (-(collisionDegree N : ℝ))| ≤
        K * M.scales.sigma t ^ (-(collisionDegree N : ℝ)) * M.scales.psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := M.killedMass_normalized_error x hx
  have hh := h_pos M.scales.spatial.rate M.scales.spatial.rate_pos x hx
  refine ⟨T₀, h M.scales.spatial.rate x * K, mul_pos hh hK, fun t hT => ?_⟩
  obtain ⟨hσ, hb⟩ := ht t hT
  have hs : 0 < h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ)) := by
    positivity
  have hid : (h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ))) *
      (M.killedMass t x / (h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ))) -
        gaussianCollisionConstant N) = M.killedMass t x -
        gaussianCollisionConstant N * h M.scales.spatial.rate x *
          M.scales.sigma t ^ (-(collisionDegree N : ℝ)) := by field_simp
  refine ⟨hσ, ?_⟩
  calc
    _ = (h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ))) *
        |M.killedMass t x / (h M.scales.spatial.rate x *
          M.scales.sigma t ^ (-(collisionDegree N : ℝ))) - gaussianCollisionConstant N| := by
      rw [← hid, abs_mul, abs_of_pos hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hs.le
    _ = _ := by ring

theorem killedMass_normalized_tendsto [NoMaxOrder T] {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) :
    Tendsto (fun t => M.killedMass t x /
      (h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ))))
      atTop (𝓝 (gaussianCollisionConstant N)) := by
  obtain ⟨T₀, K, _, ht⟩ := M.killedMass_normalized_error x hx
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' (a := fun t => K * M.scales.psiG t)
  · filter_upwards [eventually_gt_atTop T₀] with t ht'
    simpa only [Real.norm_eq_abs] using (ht t ht').2
  · simpa using (M.scales.psiG_tendsto_zero M.mean_tendsto).const_mul K

theorem killedMass_two_sided [NoMaxOrder T] {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∀ᶠ t in atTop, 0 < M.scales.sigma t ∧
      (gaussianCollisionConstant N / 2) * h M.scales.spatial.rate x *
        M.scales.sigma t ^ (-(collisionDegree N : ℝ)) ≤ M.killedMass t x ∧
      M.killedMass t x ≤ (3 * gaussianCollisionConstant N / 2) *
        h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ)) := by
  have hg := gaussianCollisionConstant_pos N
  have hh := h_pos M.scales.spatial.rate M.scales.spatial.rate_pos x hx
  have hl := (M.killedMass_normalized_tendsto x hx).eventually
    (lt_mem_nhds (by linarith : gaussianCollisionConstant N / 2 < gaussianCollisionConstant N))
  have hu := (M.killedMass_normalized_tendsto x hx).eventually
    (gt_mem_nhds (by linarith : gaussianCollisionConstant N < 3 * gaussianCollisionConstant N / 2))
  filter_upwards [hl, hu, M.scales.sigma_pos_eventually M.mean_tendsto] with t htL htU hσ
  have hs : 0 < h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ)) := by
    positivity
  refine ⟨hσ, ?_, ?_⟩
  · simpa only [mul_assoc] using (le_div_iff₀ hs).mp htL.le
  · simpa only [mul_assoc] using (div_le_iff₀ hs).mp htU.le

theorem killedMass_tendsto_zero [NoMaxOrder T] {N : ℕ} (hN : 2 ≤ N)
    (x : Fin N → ℕ) (hx : StrictMono x) :
    Tendsto (fun t => M.killedMass t x) atTop (𝓝 0) := by
  have hd : 0 < collisionDegree N := by
    unfold collisionDegree
    apply Finset.sum_pos' (fun i _ => Nat.zero_le i.val)
    exact ⟨⟨1, hN⟩, Finset.mem_univ _, by norm_num⟩
  have hscale : Tendsto (fun t => h M.scales.spatial.rate x *
      M.scales.sigma t ^ (-(collisionDegree N : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by exact_mod_cast hd :
      (0 : ℝ) < (collisionDegree N : ℝ))).comp
        (M.scales.sigma_tendsto M.mean_tendsto)).const_mul (h M.scales.spatial.rate x)
  have hl := (M.killedMass_normalized_tendsto x hx).mul hscale
  have hh := h_pos M.scales.spatial.rate M.scales.spatial.rate_pos x hx
  have he : (fun t => M.killedMass t x /
      (h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ))) *
      (h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ)))) =ᶠ[atTop]
      (fun t => M.killedMass t x) := by
    filter_upwards [M.scales.sigma_pos_eventually M.mean_tendsto] with t hσ
    apply div_mul_cancel₀
    exact (mul_pos hh (Real.rpow_pos_of_pos hσ _)).ne'
  simpa only [mul_zero] using hl.congr' he

end KarlinMcGregorModel

theorem Spatial.killedMass_eq_survival (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (t : ℝ≥0) (x : Fin N → ℕ) :
    (E.karlinMcGregorModel C).killedMass t x = PureBirth.survivalProbability E.toPureBirth t x :=
  (PureBirth.killed_hasSum_survival E.toPureBirth t x).tsum_eq

theorem Discrete.killedMass_eq_survival (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (t : ℕ) (x : Fin N → ℕ) :
    (E.karlinMcGregorModel C).killedMass t x = Mixed.survivalProbability E.toMixed 0 t x :=
  (Mixed.killed_hasSum_survival E.toMixed 0 t x).tsum_eq

theorem Spatial.collision_tail_integral (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < (E.scales C).sigma t ∧
      |PureBirth.survivalProbability E.toPureBirth t x -
        gaussianCollisionConstant N * h E.rate x *
          (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) * (E.scales C).psiG t := by
  simpa only [E.killedMass_eq_survival C, E.karlinMcGregorModel_scales C, E.scales_rate C] using (E.karlinMcGregorModel C).collision_tail_integral x hx

theorem Discrete.collision_tail_integral (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < (E.scales C).sigma t ∧
      |Mixed.survivalProbability E.toMixed 0 t x -
        gaussianCollisionConstant N * h E.rate x *
          (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) * (E.scales C).psiG t := by
  simpa only [E.killedMass_eq_survival C, E.karlinMcGregorModel_scales C, E.scales_rate C] using (E.karlinMcGregorModel C).collision_tail_integral x hx

theorem Spatial.normalized_survival_tendsto (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    Tendsto (fun t => PureBirth.survivalProbability E.toPureBirth t x /
      (h E.rate x * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))))
      atTop (𝓝 (gaussianCollisionConstant N)) := by
  simpa only [E.killedMass_eq_survival C, E.karlinMcGregorModel_scales C, E.scales_rate C] using (E.karlinMcGregorModel C).killedMass_normalized_tendsto x hx

theorem Discrete.normalized_survival_tendsto (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    Tendsto (fun t => Mixed.survivalProbability E.toMixed 0 t x /
      (h E.rate x * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))))
      atTop (𝓝 (gaussianCollisionConstant N)) := by
  simpa only [E.killedMass_eq_survival C, E.karlinMcGregorModel_scales C, E.scales_rate C] using (E.karlinMcGregorModel C).killedMass_normalized_tendsto x hx

theorem Spatial.survival_two_sided (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∀ᶠ t in atTop, 0 < (E.scales C).sigma t ∧
      (gaussianCollisionConstant N / 2) * h E.rate x *
        (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) ≤ PureBirth.survivalProbability E.toPureBirth t x ∧
      PureBirth.survivalProbability E.toPureBirth t x ≤ (3 * gaussianCollisionConstant N / 2) *
        h E.rate x * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) := by
  simpa only [E.killedMass_eq_survival C, E.karlinMcGregorModel_scales C, E.scales_rate C] using (E.karlinMcGregorModel C).killedMass_two_sided x hx

theorem Discrete.survival_two_sided (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∀ᶠ t in atTop, 0 < (E.scales C).sigma t ∧
      (gaussianCollisionConstant N / 2) * h E.rate x *
        (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) ≤ Mixed.survivalProbability E.toMixed 0 t x ∧
      Mixed.survivalProbability E.toMixed 0 t x ≤ (3 * gaussianCollisionConstant N / 2) *
        h E.rate x * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) := by
  simpa only [E.killedMass_eq_survival C, E.karlinMcGregorModel_scales C, E.scales_rate C] using (E.karlinMcGregorModel C).killedMass_two_sided x hx

theorem Spatial.survival_tendsto_zero (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ℕ) (hx : StrictMono x) :
    Tendsto (fun t => PureBirth.survivalProbability E.toPureBirth t x) atTop (𝓝 0) := by
  simpa only [E.killedMass_eq_survival C] using (E.karlinMcGregorModel C).killedMass_tendsto_zero hN x hx

theorem Discrete.survival_tendsto_zero (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ℕ) (hx : StrictMono x) :
    Tendsto (fun t => Mixed.survivalProbability E.toMixed 0 t x) atTop (𝓝 0) := by
  simpa only [E.killedMass_eq_survival C] using (E.karlinMcGregorModel C).killedMass_tendsto_zero hN x hx

end CollisionTail
