module
public import Bernoulli.GaussianWindowLaw

/-! Explicit cutoff and Gaussian smoothing scales for the logarithmic rate. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

noncomputable def gaussianCutoffRadius (L q : ℝ) : ℝ := L ^ (1 / (12 * (q + 1)))
noncomputable def gaussianWidth (L : ℝ) : ℝ := 4 * L ^ (-(1 / 3 : ℝ))

 theorem gaussianCutoffRadius_one_le (L q : ℝ) (hL : 1 ≤ L) (hq : 0 ≤ q) : 1 ≤ gaussianCutoffRadius L q := by
  exact Real.one_le_rpow hL (by positivity)

 theorem gaussianCutoffRadius_growth (L q : ℝ) (hL : 1 ≤ L) (hq : 0 ≤ q) :
    gaussianCutoffRadius L q ^ q ≤ L ^ (1 / 12 : ℝ) ∧
    gaussianCutoffRadius L q ^ 2 ≤ L ^ (1 / 6 : ℝ) ∧
    gaussianCutoffRadius L q ^ (q - 12 * (q + 1)) ≤ L ^ (-(1 / 4 : ℝ)) := by
  have hL₀ : 0 ≤ L := by linarith
  have hd : 0 < 12 * (q + 1) := by linarith
  unfold gaussianCutoffRadius
  rw [← Real.rpow_mul hL₀, ← Real.rpow_mul_natCast hL₀, ← Real.rpow_mul hL₀]
  refine ⟨Real.rpow_le_rpow_of_exponent_le hL ?_, Real.rpow_le_rpow_of_exponent_le hL ?_,
    Real.rpow_le_rpow_of_exponent_le hL ?_⟩
  · have he : 1 / (12 * (q + 1)) * q = q / (12 * (q + 1)) := by ring
    rw [he]
    exact (div_le_iff₀ hd).mpr (by nlinarith)
  · push_cast
    have he : 1 / (12 * (q + 1)) * 2 = 2 / (12 * (q + 1)) := by ring
    rw [he]
    exact (div_le_iff₀ hd).mpr (by nlinarith)
  · have he : 1 / (12 * (q + 1)) * (q - 12 * (q + 1)) = (q - 12 * (q + 1)) / (12 * (q + 1)) := by ring
    rw [he]
    exact (div_le_iff₀ hd).mpr (by nlinarith)

 theorem gaussianWidth_pos (L : ℝ) (hL : 0 < L) : 0 < gaussianWidth L := by
  unfold gaussianWidth
  positivity

 theorem gaussianWidth_jacobian (N : ℕ) (L : ℝ) (hL : 0 < L) :
    (gaussianWidth L ^ N)⁻¹ ≤ L ^ ((N : ℝ) / 3) := by
  have hp : 0 < L ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hL _
  have hcomp : L ^ (-(1 / 3 : ℝ)) ≤ gaussianWidth L := by unfold gaussianWidth; linarith
  have hh := (inv_le_inv₀ (pow_pos (gaussianWidth_pos L hL) N) (pow_pos hp N)).mpr
    (pow_le_pow_left₀ hp.le hcomp N)
  apply hh.trans_eq
  rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_neg hL.le]
  congr 1
  ring

 theorem gaussianWidth_frequency (L : ℝ) (hL : 0 < L) :
    (gaussianWidth L * L ^ (5 / 12 : ℝ)) ^ 2 / 4 = 4 * L ^ (1 / 6 : ℝ) := by
  have he : gaussianWidth L * L ^ (5 / 12 : ℝ) = 4 * L ^ (1 / 12 : ℝ) := by
    unfold gaussianWidth
    rw [mul_assoc, ← Real.rpow_add hL]
    norm_num
  rw [he, mul_pow, ← Real.rpow_mul_natCast hL.le]
  norm_num
  ring

 theorem GaussianTest.cutoff_scale_bound {N : ℕ} {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH : GaussianTest H) (L : ℝ) (hL : 1 ≤ L) :
    hH.C * (1 + (2 * gaussianCutoffRadius L hH.q) ^ hH.q) ≤
      (hH.C * (1 + (2 : ℝ) ^ hH.q)) * L ^ (1 / 12 : ℝ) := by
  have hA := gaussianCutoffRadius_one_le L hH.q hL hH.q_nonneg
  have hg := (gaussianCutoffRadius_growth L hH.q hL hH.q_nonneg).1
  rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ gaussianCutoffRadius L hH.q)]
  have hpow : 1 ≤ L ^ (1 / 12 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH.q)
  have hC := hH.C_pos
  nlinarith

namespace ScaleData
variable {T : Type} [SemilatticeSup T] [Nonempty T] (S : ScaleData T)

 theorem log_exp_gamma_le_psi (hm : Tendsto S.mean atTop atTop) (a b C r : ℝ)
    (hb : 0 < b) (hC : 0 ≤ C) (hr : r < 1) :
    ∀ᶠ t in atTop, S.gaussianLogScale t ^ a * Real.exp (C * S.gaussianLogScale t ^ r) * S.gamma t ^ b ≤ S.psiG t := by
  have ht := (S.logScale_sublinear_exp hm (a + 1 / 4) b C r hb hC hr).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [ht, S.gaussianLogScale_pos_eventually hm] with t ht hL
  have hLp : 0 < S.gaussianLogScale t := by linarith
  have hp : 0 < S.gaussianLogScale t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLp _
  apply (mul_le_mul_iff_left₀ hp).mp
  have he : (S.gaussianLogScale t ^ a * Real.exp (C * S.gaussianLogScale t ^ r) * S.gamma t ^ b) * S.gaussianLogScale t ^ (1 / 4 : ℝ) =
      S.gaussianLogScale t ^ (a + 1 / 4) * Real.exp (C * S.gaussianLogScale t ^ r) * S.gamma t ^ b := by rw [Real.rpow_add hLp]; ring
  have hψ : S.psiG t * S.gaussianLogScale t ^ (1 / 4 : ℝ) = 1 := by
    change S.gaussianLogScale t ^ (-(1 / 4 : ℝ)) * S.gaussianLogScale t ^ (1 / 4 : ℝ) = 1
    rw [← Real.rpow_add hLp]
    norm_num
  rw [he, hψ]
  exact ht.le

 theorem log_exp_decay_le_psi (hm : Tendsto S.mean atTop atTop) (a r c : ℝ)
    (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ t in atTop, S.gaussianLogScale t ^ a * Real.exp (-c * S.gaussianLogScale t ^ r) ≤ S.psiG t := by
  have ht := ((Saddle.tendsto_power_exp (a + 1 / 4) r c hr hc).comp (S.gaussianLogScale_tendsto hm)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [ht, S.gaussianLogScale_pos_eventually hm] with t ht hL
  have hLp : 0 < S.gaussianLogScale t := by linarith
  have hp : 0 < S.gaussianLogScale t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLp _
  apply (mul_le_mul_iff_left₀ hp).mp
  change (S.gaussianLogScale t ^ a * Real.exp (-c * S.gaussianLogScale t ^ r)) * S.gaussianLogScale t ^ (1 / 4 : ℝ) ≤ _
  have he : (S.gaussianLogScale t ^ a * Real.exp (-c * S.gaussianLogScale t ^ r)) * S.gaussianLogScale t ^ (1 / 4 : ℝ) =
      S.gaussianLogScale t ^ (a + 1 / 4) * Real.exp (-c * S.gaussianLogScale t ^ r) := by rw [Real.rpow_add hLp]; ring
  have hψ : S.psiG t * S.gaussianLogScale t ^ (1 / 4 : ℝ) = 1 := by
    change S.gaussianLogScale t ^ (-(1 / 4 : ℝ)) * S.gaussianLogScale t ^ (1 / 4 : ℝ) = 1
    rw [← Real.rpow_add hLp]
    norm_num
  rw [he, hψ]
  exact ht.le

end ScaleData
end CollisionTail
