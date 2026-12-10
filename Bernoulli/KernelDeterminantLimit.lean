module
public import Bernoulli.KernelDeterminantError

/-! Uniform asymptotics of the actual kernel-ratio determinant on the
endpoint window, with the exact Gaussian error rate. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous Complex Metric Set Filter
open scoped Topology
namespace CollisionTail

theorem ScaleData.exp_le_psi_power {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) (q c : ℝ) (hq : 0 < q) (hc : 0 < c)
    (d : ℕ) :
    ∀ᶠ t in atTop, Real.exp (-c * S.sigma t ^ q) ≤ S.psiG t * (S.sigma t)⁻¹ ^ d := by
  have hh := ((Saddle.tendsto_power_exp ((d + 1 : ℕ) : ℝ) q c hq hc).comp
    (S.sigma_tendsto hm)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hh, S.sigma_pos_eventually hm, S.sigma_inv_le_sqrt_gamma_eventually hm,
    S.sqrt_gamma_le_psi hm] with t ht hσ ha hψ
  change S.sigma t ^ ((d + 1 : ℕ) : ℝ) * Real.exp (-c * S.sigma t ^ q) < 1 at ht
  rw [Real.rpow_natCast] at ht
  have hp : Real.exp (-c * S.sigma t ^ q) ≤ (S.sigma t)⁻¹ ^ (d + 1) := by
    rw [inv_pow, ← one_div]
    exact (le_div_iff₀ (pow_pos hσ _)).mpr (by nlinarith only [ht])
  rw [pow_succ] at hp
  exact hp.trans (by nlinarith [mul_le_mul_of_nonneg_left (ha.trans hψ) (pow_nonneg (inv_nonneg.mpr hσ.le) d)])

theorem DecouplingModel.kernel_determinant_limit {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (P : CurvatureReplacementProperties M.scales M.phase)
    {N : ℕ} (x : Fin N → ℕ) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ᶠ t in atTop,
      ∀ (y : Fin N → ℕ) (R : ℝ), (∀ i, M.scales.inWindow t (y i)) → 1 ≤ R →
      (∀ i, ‖stationaryShift M.scales M.phase t (y i)‖ ≤ R) →
      ‖(Matrix.of fun i j => M.kernelRatio t (x i) (y j)).det -
        (h M.scales.spatial.rate x : ℂ) *
          (Matrix.vandermonde (fun j => stationaryShift M.scales M.phase t (y j))).det *
            ((M.scales.sigma t)⁻¹ : ℂ) ^ collisionDegree N‖ ≤
        C * M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N * R ^ p := by
  obtain ⟨C₁, p, hC₁, hlocal⟩ := M.local_determinant_limit P x
  obtain ⟨C₂, hC₂, hkernel⟩ := M.kernel_determinant_error P x
  refine ⟨C₁ + C₂, p, add_pos hC₁ hC₂, ?_⟩
  filter_upwards [hlocal, hkernel,
    M.scales.exp_le_psi_power M.mean_tendsto (2 / 3) decouplingExponent (by norm_num)
      decouplingExponent_pos (collisionDegree N),
    M.scales.psiG_le_one M.mean_tendsto] with t hl hk he hψ y R hy hR hU
  have hh := norm_add_le
    ((Matrix.of fun i j => M.kernelRatio t (x i) (y j)).det -
      (Matrix.of fun i j => M.localEntry t (x i) (y j)).det)
    ((Matrix.of fun i j => M.localEntry t (x i) (y j)).det -
      (h M.scales.spatial.rate x : ℂ) *
        (Matrix.vandermonde (fun j => stationaryShift M.scales M.phase t (y j))).det *
          ((M.scales.sigma t)⁻¹ : ℂ) ^ collisionDegree N)
  rw [sub_add_sub_cancel] at hh
  apply hh.trans
  have h₁ := hl y R hy hR hU
  have h₂ := (hk y hy).trans (mul_le_mul_of_nonneg_left he hC₂.le)
  have hp := one_le_pow₀ hR (n := p)
  have hn : 0 ≤ M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N := by
    have hs : 0 ≤ M.scales.sigma t := Real.sqrt_nonneg _
    exact mul_nonneg hψ.1.le (pow_nonneg (inv_nonneg.mpr hs) _)
  have h₃ := mul_le_mul_of_nonneg_left hp (mul_nonneg hC₂.le hn)
  nlinarith only [h₁, h₂, h₃]

end CollisionTail
