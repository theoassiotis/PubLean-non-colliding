module
public import Bernoulli.ShiftedKernels

/-! The survival ratio underlying the conditioning limit in Corollary 1.14. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

theorem survival_ratio_of_normalized_limits {T : Type} [SemilatticeSup T] [Nonempty T]
    (a b H G : T → ℝ) (A hx hy : ℝ) (d : ℕ) (hA : 0 < A) (hhx : 0 < hx) (hhy : 0 < hy)
    (ha : ∀ᶠ s in atTop, 0 < a s) (hb : ∀ᶠ s in atTop, 0 < b s)
    (hH : Tendsto (fun s => H s / (hx * (a s) ^ (-(d : ℝ)))) atTop (𝓝 A))
    (hG : Tendsto (fun s => G s / (hy * (b s) ^ (-(d : ℝ)))) atTop (𝓝 A))
    (hratio : Tendsto (fun s => b s / a s) atTop (𝓝 1)) :
    Tendsto (fun s => G s / H s) atTop (𝓝 (hy / hx)) := by
  have hl := ((hG.div hH hA.ne').mul ((hratio.inv₀ one_ne_zero).pow d)).mul_const (hy / hx)
  simp only [div_self hA.ne', inv_one, one_pow, one_mul] at hl
  apply hl.congr'
  filter_upwards [ha, hb, hH.eventually (lt_mem_nhds hA)] with s has hbs hHs
  have hd : 0 < hx * (a s) ^ (-(d : ℝ)) := by positivity
  have hHs' : 0 < H s := by
    have hh := (lt_div_iff₀ hd).mp hHs
    simpa only [zero_mul] using hh
  change (G s / (hy * (b s) ^ (-(d : ℝ)))) /
    (H s / (hx * (a s) ^ (-(d : ℝ)))) * ((b s / a s)⁻¹) ^ d * (hy / hx) = G s / H s
  simp only [Real.rpow_neg has.le, Real.rpow_neg hbs.le, Real.rpow_natCast, inv_div, div_pow]
  field_simp [has.ne', hbs.ne', hhx.ne', hhy.ne', hHs'.ne']

theorem Spatial.survival_ratio_tendsto (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (r : ℝ≥0) (x y : Fin N → ℕ) (hx : StrictMono x) (hy : StrictMono y) :
    Tendsto (fun s => PureBirth.survivalProbability E.toPureBirth (s - r) y /
      PureBirth.survivalProbability E.toPureBirth s x) atTop (𝓝 (h E.rate y / h E.rate x)) := by
  obtain ⟨_, _, hshift⟩ := E.lemma_4_1_paper C
  have hH := E.normalized_survival_tendsto C x hx
  have hG := (E.normalized_survival_tendsto C y hy).comp (nnreal_sub_tendsto_atTop r)
  apply survival_ratio_of_normalized_limits (E.scales C).sigma (E.shiftedScales C r).sigma
    (fun s => PureBirth.survivalProbability E.toPureBirth s x)
    (fun s => PureBirth.survivalProbability E.toPureBirth (s - r) y)
    (gaussianCollisionConstant N) (h E.rate x) (h E.rate y) (collisionDegree N)
    (gaussianCollisionConstant_pos N) (h_pos _ E.rate_pos x hx) (h_pos _ E.rate_pos y hy)
    ((E.scales C).sigma_pos_eventually (E.mean_tendsto C))
    ((E.shiftedScales C r).sigma_pos_eventually (E.shifted_mean_tendsto C r)) hH hG
    (hshift r).2.1

theorem Discrete.survival_ratio_tendsto (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (r : ℕ) (x y : Fin N → ℕ) (hx : StrictMono x) (hy : StrictMono y) :
    Tendsto (fun s => Mixed.survivalProbability E.toMixed r (s - r) y /
      Mixed.survivalProbability E.toMixed 0 s x) atTop (𝓝 (h E.rate y / h E.rate x)) := by
  obtain ⟨_, _, hshift⟩ := E.lemma_4_1_paper C
  have hH := E.normalized_survival_tendsto C x hx
  have hG := ((E.shift r).normalized_survival_tendsto C y hy).comp (nat_sub_tendsto_atTop r)
  simp only [E.shift_survival, Nat.add_zero] at hG
  apply survival_ratio_of_normalized_limits (E.scales C).sigma (E.shiftedScales C r).sigma
    (fun s => Mixed.survivalProbability E.toMixed 0 s x)
    (fun s => Mixed.survivalProbability E.toMixed r (s - r) y)
    (gaussianCollisionConstant N) (h E.rate x) (h E.rate y) (collisionDegree N)
    (gaussianCollisionConstant_pos N) (h_pos _ E.toSpatial.rate_pos x hx) (h_pos _ E.toSpatial.rate_pos y hy)
    ((E.scales C).sigma_pos_eventually E.meanSum_tendsto)
    ((E.shiftedScales C r).sigma_pos_eventually (E.shifted_mean_tendsto C r)) hH hG
    (hshift r).2.1

end CollisionTail
