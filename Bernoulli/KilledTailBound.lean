module
public import Bernoulli.WindowExpectationComparison

/-! Removing the endpoint-window restriction in (253), using the actual
independent localization estimate and domination of killed path weights. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Complex Set Filter
open scoped Topology NNReal
namespace CollisionTail
namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

theorem productWindow_exponential {N : ℕ} (x : Fin N → ℕ) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ᶠ t in atTop,
      (M.productLaw t x).real (M.productWindow t)ᶜ ≤ D * Real.exp (-c * M.scales.sigma t) := by
  obtain ⟨_, c, _, hc, T₀, ht⟩ := M.toLocalizationModel.one_time_localization
  choose D hD htail using fun i : Fin N => ht (x i)
  let C := (∑ i, D i) + 1
  have hsum : 0 ≤ ∑ i, D i := Finset.sum_nonneg (fun i _ => (hD i).le)
  refine ⟨C, c, by dsimp [C]; positivity, hc, ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with t hT
  have (i : Fin N) := M.probability t (x i)
  have he : (M.productWindow t)ᶜ = ⋃ i : Fin N, {y : Fin N → ℕ | ¬M.scales.inWindow t (y i)} := by
    ext y
    simp only [productWindow, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, not_forall]
  rw [he]
  apply (measureReal_iUnion_fintype_le _).trans
  have hcoord (i : Fin N) : (M.productLaw t x).real {y | ¬M.scales.inWindow t (y i)} =
      (M.law t (x i)).real {m | ¬M.scales.inWindow t m} := by
    have hm := (measurePreserving_eval (μ := fun i => M.law t (x i)) i).measure_preimage
      ((Set.to_countable {m | ¬M.scales.inWindow t m}).measurableSet.nullMeasurableSet)
    exact congrArg ENNReal.toReal hm
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    (hcoord i).trans_le (htail i t hT).2)
  rw [← Finset.sum_mul] at hh
  apply hh.trans
  dsimp [C]
  nlinarith [Real.exp_pos (-c * M.scales.sigma t)]

end GaussianModel
namespace KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : KarlinMcGregorModel T)

theorem killed_complement_bound {N : ℕ} (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      ‖M.killedExpectation t x F -
        (∫ y in M.toGaussianModel.productWindow t, M.killedObservable t x F y
          ∂M.toGaussianModel.productLaw t x)‖ ≤
        C * M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N := by
  obtain ⟨D, c, hD, hc, htail⟩ := M.toGaussianModel.productWindow_exponential x
  refine ⟨B * D + 1, by positivity, ?_⟩
  filter_upwards [htail, M.scales.exp_le_psi_power M.mean_tendsto 1 c (by norm_num) hc (collisionDegree N)]
    with t ht he
  simp only [Real.rpow_one] at he
  have hi := M.killedObservable_integrable t x F B hB hF
  unfold killedExpectation
  rw [← integral_add_compl (M.toGaussianModel.productWindow_measurable t) hi, add_sub_cancel_left]
  apply (norm_integral_le_integral_norm _).trans
  have hiN : IntegrableOn (fun y => ‖M.killedObservable t x F y‖)
      (M.toGaussianModel.productWindow t)ᶜ (M.toGaussianModel.productLaw t x) := hi.norm.integrableOn
  have hc : IntegrableOn (fun _y : Fin N → ℕ => B) (M.toGaussianModel.productWindow t)ᶜ
      (M.toGaussianModel.productLaw t x) := integrable_const B
  have hh := integral_mono hiN hc (fun y => M.killedObservable_bound t x F B hB hF y)
  rw [setIntegral_const, smul_eq_mul] at hh
  apply hh.trans
  have h₁ := mul_le_mul_of_nonneg_left ht hB
  have h₂ := mul_le_mul_of_nonneg_left he (mul_nonneg hB hD.le)
  have hn := (Real.exp_pos (-c * M.scales.sigma t)).le.trans he
  nlinarith only [h₁, h₂, hn]

end KarlinMcGregorModel
end CollisionTail
