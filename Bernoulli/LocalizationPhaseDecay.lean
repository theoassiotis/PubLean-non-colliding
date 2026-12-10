module
public import Bernoulli.LocalizationChernoff

/-! Exponential phase decay at deterministic real Chernoff parameters. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology
namespace CollisionTail

theorem LocalizationModel.phase_decay {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : LocalizationModel T) :
    ∃ κ A a c : ℝ, 0 < κ ∧ 0 < A ∧ 0 < a ∧ 0 < c ∧ ∀ᶠ t in atTop,
      LocalizationBoundaryCertificate M.scales t κ A ∧
      |a * M.scales.gamma t| < M.scales.spatial.bounds.Rtwo ∧
      (M.family.phase t (M.scales.upperBoundary κ t) ((-a * M.scales.gamma t : ℝ) : ℂ)).re ≤ -c * M.scales.sigma t ∧
      (M.family.phase t (M.scales.lowerBoundary κ t) ((a * M.scales.gamma t : ℝ) : ℂ)).re ≤ -c * M.scales.sigma t := by
  obtain ⟨κ, A, hκ, hA, hb⟩ := localization_boundaries M.properties M.mean_tendsto
  obtain ⟨_, _, M₁, M₂, _, _, _, hM₁, hM₂, _, _, _, hder, _⟩ := M.properties.uniform_estimates
  let H := M₁ * M₂ ^ 2
  have hH : 0 < H := by dsimp [H]; positivity
  let a := A / (2 * H)
  let c := A * a / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hHa : H * a = A / 2 := by dsimp [a]; field_simp
  have hg : Tendsto (fun t => a * M.scales.gamma t) atTop (𝓝 0) := by
    simpa only [mul_zero] using (M.scales.gamma_tendsto_zero M.mean_tendsto).const_mul a
  have hsmall := hg.eventually (gt_mem_nhds M.scales.spatial.bounds.Rtwo_pos)
  refine ⟨κ, A, a, c, hκ, hA, ha, hc, ?_⟩
  filter_upwards [hb, hder, hsmall, M.scales.gamma_sq_sigma_sq_eventually M.mean_tendsto]
    with t B hd hs hscale
  have hw : |a * M.scales.gamma t| < M.scales.spatial.bounds.Rtwo := by
    rwa [abs_of_pos (mul_pos ha B.gamma_pos)]
  have hw' : |-a * M.scales.gamma t| < M.scales.spatial.bounds.Rtwo := by
    rw [neg_mul, abs_neg]
    exact hw
  have hbound (m : ℕ) (hm : M.scales.inWindow t m) :
      ∀ z ∈ ball 0 M.scales.spatial.bounds.Rtwo,
        ‖iteratedDeriv 2 (M.family.phase t m) z‖ ≤ H * M.scales.sigma t ^ 2 := by
    intro z hz
    simpa only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul] using hd m hm 2 (by norm_num) z hz
  have hu := M.family.linear_remainder t (M.scales.upperBoundary κ t) H (-a * M.scales.gamma t)
    hH.le hw' (M.phase_zero t _) (hbound _ B.upper_window)
  have hl := M.family.linear_remainder t (M.scales.lowerBoundary κ t) H (a * M.scales.gamma t)
    hH.le hw (M.phase_zero t _) (hbound _ B.lower_window)
  exact ⟨B, hw,
    chernoff_quadratic_upper (fun w => (M.family.phase t (M.scales.upperBoundary κ t) (w : ℂ)).re)
      _ _ _ A H a hA ha B.gamma_pos hHa B.upper_slope hscale hu,
    chernoff_quadratic_lower (fun w => (M.family.phase t (M.scales.lowerBoundary κ t) (w : ℂ)).re)
      _ _ _ A H a hA ha B.gamma_pos hHa B.lower_slope hscale hl⟩

end CollisionTail
