module

public import Bernoulli.ProbabilityMassConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scheffe's argument for probability densities on an arbitrary path space. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory
open scoped Topology

namespace CollisionTail

theorem density_scheffe {I Ω : Type*} [MeasurableSpace Ω] {l : Filter I}
    [l.IsCountablyGenerated] (μ : Measure Ω) (p : I → Ω → ℝ) (q : Ω → ℝ)
    (hp : ∀ n ω, 0 ≤ p n ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpi : ∀ n, Integrable (p n) μ) (hqi : Integrable q μ)
    (hpsum : ∀ n, ∫ ω, p n ω ∂μ = 1) (hqsum : ∫ ω, q ω ∂μ = 1)
    (hpoint : ∀ ω, Tendsto (fun n => p n ω) l (𝓝 (q ω))) :
    Tendsto (fun n => ∫ ω, |p n ω - q ω| ∂μ) l (𝓝 0) := by
  have hmin (n : I) : Integrable (fun ω => min (p n ω) (q ω)) μ :=
    hqi.mono' (((hpi n).1.aemeasurable.min hqi.1.aemeasurable).aestronglyMeasurable) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hp n ω) (hq ω))]
      exact min_le_right _ _)
  have hm : Tendsto (fun n => ∫ ω, min (p n ω) (q ω) ∂μ) l (𝓝 1) := by
    rw [← hqsum]
    apply tendsto_integral_filter_of_dominated_convergence q
      (Eventually.of_forall fun n => (hmin n).1)
      (Eventually.of_forall fun n => Eventually.of_forall fun ω => ?_) hqi
      (Eventually.of_forall fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hp n ω) (hq ω))]
      exact min_le_right _ _
    · simpa only [min_self] using (hpoint ω).min (tendsto_const_nhds (x := q ω))
  have he (n : I) : (∫ ω, |p n ω - q ω| ∂μ) =
      2 - 2 * ∫ ω, min (p n ω) (q ω) ∂μ := by
    have ha (ω : Ω) : |p n ω - q ω| = p n ω + q ω - 2 * min (p n ω) (q ω) := by
      rcases le_total (p n ω) (q ω) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [ha]
    rw [integral_sub (f := fun ω => p n ω + q ω) (g := fun ω => 2 * min (p n ω) (q ω))
      (by simpa only [Pi.add_apply] using! (hpi n).add hqi) ((hmin n).const_mul 2), integral_add (hpi n) hqi,
      integral_const_mul, hpsum, hqsum]
    norm_num
  simp_rw [he]
  convert tendsto_const_nhds.sub (hm.const_mul 2) using 1
  norm_num

theorem density_mul_bounded_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p F : Ω → ℝ) (B : ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpi : Integrable p μ)
    (hFm : AEStronglyMeasurable F μ) (hF : ∀ ω, |F ω| ≤ B) :
    Integrable (fun ω => p ω * F ω) μ := by
  apply (hpi.mul_const B).mono' (hpi.1.mul hFm)
  apply Eventually.of_forall
  intro ω
  change ‖p ω * F ω‖ ≤ p ω * B
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp ω), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hF ω) (hp ω)

theorem density_bounded_functional {I Ω : Type*} [MeasurableSpace Ω] {l : Filter I}
    [l.IsCountablyGenerated] (μ : Measure Ω) (p : I → Ω → ℝ) (q F : Ω → ℝ) (B : ℝ)
    (hp : ∀ n ω, 0 ≤ p n ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpi : ∀ n, Integrable (p n) μ) (hqi : Integrable q μ)
    (hpsum : ∀ n, ∫ ω, p n ω ∂μ = 1) (hqsum : ∫ ω, q ω ∂μ = 1)
    (hpoint : ∀ ω, Tendsto (fun n => p n ω) l (𝓝 (q ω)))
    (hFm : AEStronglyMeasurable F μ) (hF : ∀ ω, |F ω| ≤ B) :
    Tendsto (fun n => ∫ ω, p n ω * F ω ∂μ) l (𝓝 (∫ ω, q ω * F ω ∂μ)) := by
  have hL := (density_scheffe μ p q hp hq hpi hqi hpsum hqsum hpoint).const_mul B
  simp only [mul_zero] at hL
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hL
  have hs₁ := density_mul_bounded_integrable μ (p n) F B (hp n) (hpi n) hFm hF
  have hs₂ := density_mul_bounded_integrable μ q F B hq hqi hFm hF
  rw [← integral_sub hs₁ hs₂, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hs₁.sub hs₂).norm (((hpi n).sub hqi).abs.const_mul B)
  intro ω
  change ‖p n ω * F ω - q ω * F ω‖ ≤ B * |p n ω - q ω|
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hF ω) (abs_nonneg _)).trans_eq (mul_comm _ _)

end CollisionTail
