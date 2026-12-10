module
public import Bernoulli.DecouplingGeometry

/-! Uniform threshold increases used in the saddle normalization. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology
namespace Saddle

theorem tendsto_power_exp (p q c : ℝ) (hq : 0 < q) (hc : 0 < c) :
    Tendsto (fun b : ℝ => b ^ p * Real.exp (-c * b ^ q)) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / q) c hc).comp (tendsto_rpow_atTop hq)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  change (b ^ q) ^ (p / q) * Real.exp (-c * b ^ q) = _
  rw [← Real.rpow_mul hb.le]
  congr 2
  field_simp

theorem sqrt_exp_absorption : ∀ᶠ b : ℝ in atTop,
    b ^ (1 / 2 : ℝ) * Real.exp (-b ^ (1 / 3 : ℝ) / 4) ≤
      Real.exp (-b ^ (1 / 3 : ℝ) / 8) := by
  have hh := (tendsto_power_exp (1 / 2) (1 / 3) (1 / 8) (by norm_num) (by norm_num)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hh] with b hb
  have he : Real.exp (-b ^ (1 / 3 : ℝ) / 4) =
      Real.exp (-(1 / 8 : ℝ) * b ^ (1 / 3 : ℝ)) * Real.exp (-b ^ (1 / 3 : ℝ) / 8) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb.le (Real.exp_pos _).le).trans_eq (one_mul _)

end Saddle
namespace CollisionTail

theorem SaddleProperties.uniform_curvature_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ} (P : SaddleProperties S phase)
    (hm : Tendsto S.mean atTop atTop) {p : ℝ → Prop} (hp : ∀ᶠ b in atTop, p b) :
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m → p (saddleCurvature (phase t m)) := by
  obtain ⟨K, Q, r, _, _, _, _, hcert⟩ := P
  obtain ⟨B, hB⟩ := eventually_atTop.mp hp
  have hs : Tendsto (fun t => S.sigma t ^ 2 / 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (S.sigma_tendsto hm)).atTop_div_const (by norm_num)
  filter_upwards [hcert, hs.eventually (eventually_ge_atTop B)] with t hc hs m hmwin
  exact hB _ (hs.trans (hc m hmwin).curvature_lower)

end CollisionTail
