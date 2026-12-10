module
public import Bernoulli.KilledTailBound
public import Bernoulli.HarmonicPositivity

/-! Proposition 3.10, equation (240): quantitative Karlin--McGregor
asymptotics for the actual independently killed endpoint weights. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Complex Set Filter
open scoped Topology NNReal
namespace CollisionTail

theorem collisionDegree_eq (N : ℕ) : collisionDegree N = N * (N - 1) / 2 := by
  rw [collisionDegree, Fin.sum_univ_eq_sum_range (fun i => i) N, Finset.sum_range_id]

theorem collisionDegree_twice (N : ℕ) : collisionDegree N * 2 = N * (N - 1) := by
  rw [collisionDegree, Fin.sum_univ_eq_sum_range (fun i => i) N, Finset.sum_range_id_mul_two]

namespace KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] [NoMaxOrder T] (M : KarlinMcGregorModel T)

theorem killed_expectation_comparison {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (L : ℝ≥0)
    (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      ‖M.killedExpectation t x F - (M.leadingScale t x : ℂ) *
          (∫ y in M.toGaussianModel.productWindow t, M.leadingObservable t F y
            ∂M.toGaussianModel.productLaw t (fun _ : Fin N => 0))‖ ≤
        C * M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N := by
  obtain ⟨C₁, hC₁, h₁⟩ := M.window_expectation_comparison x hx F B L hB hF hL
  obtain ⟨C₂, hC₂, h₂⟩ := M.killed_complement_bound x F B hB hF
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂] with t h₁ h₂
  have hh := norm_add_le
    (M.killedExpectation t x F - ∫ y in M.toGaussianModel.productWindow t,
      M.killedObservable t x F y ∂M.toGaussianModel.productLaw t x)
    ((∫ y in M.toGaussianModel.productWindow t, M.killedObservable t x F y
      ∂M.toGaussianModel.productLaw t x) - (M.leadingScale t x : ℂ) *
        (∫ y in M.toGaussianModel.productWindow t, M.leadingObservable t F y
          ∂M.toGaussianModel.productLaw t (fun _ : Fin N => 0)))
  rw [sub_add_sub_cancel] at hh
  exact hh.trans (by nlinarith only [h₁, h₂])

omit [NoMaxOrder T] in
theorem leadingScale_eq_rpow {N : ℕ} (t : T) (x : Fin N → ℕ) (hσ : 0 < M.scales.sigma t) :
    M.leadingScale t x = h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ)) := by
  rw [leadingScale, Real.rpow_neg hσ.le, Real.rpow_natCast, inv_pow]

/-- The full normalized bound (240), with no assumed killed-process
convergence or determinant-error premise. -/
theorem proposition_3_10 {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (L : ℝ≥0)
    (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : T, ∃ C : ℝ, 0 < C ∧ ∀ t > T₀,
      0 < M.scales.sigma t ∧ 0 < M.leadingScale t x ∧
      ‖M.killedExpectation t x F / (M.leadingScale t x : ℂ) - gaussianChamberExpectation F‖ ≤
        C * M.scales.psiG t := by
  have hh : 0 < h M.scales.spatial.rate x := h_pos _ M.scales.spatial.rate_pos x hx
  obtain ⟨CK, hCK, hK⟩ := M.killed_expectation_comparison x hx F B L hB hF hL
  obtain ⟨CG, hCG, hG⟩ := M.gaussian_leading_limit F B L hF hL
  let C := CK / h M.scales.spatial.rate x + CG + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hFinal : ∀ᶠ t in atTop, 0 < M.scales.sigma t ∧ 0 < M.leadingScale t x ∧
      ‖M.killedExpectation t x F / (M.leadingScale t x : ℂ) - gaussianChamberExpectation F‖ ≤
        C * M.scales.psiG t := by
    filter_upwards [hK, hG, M.scales.sigma_pos_eventually M.mean_tendsto,
      M.scales.psiG_le_one M.mean_tendsto] with t hK hG hσ hψ
    let a := (M.scales.sigma t)⁻¹ ^ collisionDegree N
    have ha : 0 < a := pow_pos (inv_pos.mpr hσ) _
    have hs : 0 < M.leadingScale t x := mul_pos hh ha
    have hsC : (M.leadingScale t x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    let I := ∫ y in M.toGaussianModel.productWindow t, M.leadingObservable t F y
      ∂M.toGaussianModel.productLaw t (fun _ : Fin N => 0)
    have hid : M.killedExpectation t x F / (M.leadingScale t x : ℂ) - gaussianChamberExpectation F =
        (M.killedExpectation t x F - (M.leadingScale t x : ℂ) * I) / (M.leadingScale t x : ℂ) +
          (I - gaussianChamberExpectation F) := by field_simp; ring
    have hdiv : ‖(M.killedExpectation t x F - (M.leadingScale t x : ℂ) * I) /
        (M.leadingScale t x : ℂ)‖ ≤ CK / h M.scales.spatial.rate x * M.scales.psiG t := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      have hd := div_le_div_of_nonneg_right hK hs.le
      apply hd.trans_eq
      change CK * M.scales.psiG t * a / (h M.scales.spatial.rate x * a) = _
      field_simp
    refine ⟨hσ, hs, ?_⟩
    rw [hid]
    apply (norm_add_le _ _).trans
    dsimp only [C]
    nlinarith only [hdiv, hG.2, hψ.1.le]
  obtain ⟨T₀, ht⟩ := eventually_atTop.mp hFinal
  exact ⟨T₀, C, hC, fun t hT => ht t hT.le⟩

end KarlinMcGregorModel

theorem Spatial.proposition_3_10 (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < (E.scales C).sigma t ∧ 0 < (E.karlinMcGregorModel C).leadingScale t x ∧
      ‖(E.karlinMcGregorModel C).killedExpectation t x F /
          ((E.karlinMcGregorModel C).leadingScale t x : ℂ) - gaussianChamberExpectation F‖ ≤
        K * (E.scales C).psiG t :=
  (E.karlinMcGregorModel C).proposition_3_10 x hx F B L hB hF hL

theorem Discrete.proposition_3_10 (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < (E.scales C).sigma t ∧ 0 < (E.karlinMcGregorModel C).leadingScale t x ∧
      ‖(E.karlinMcGregorModel C).killedExpectation t x F /
          ((E.karlinMcGregorModel C).leadingScale t x : ℂ) - gaussianChamberExpectation F‖ ≤
        K * (E.scales C).psiG t :=
  (E.karlinMcGregorModel C).proposition_3_10 x hx F B L hB hF hL

end CollisionTail
