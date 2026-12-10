module
public import Bernoulli.GaussianExponentialTail

/-! The endpoint-restricted vector law and the moment/localization estimates
needed to remove a bounded physical cutoff. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail.GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

noncomputable def productLaw {N : ℕ} (t : T) (x : Fin N → ℕ) : Measure (Fin N → ℕ) :=
  Measure.pi (fun i => M.law t (x i))
instance productLaw_probability {N : ℕ} (t : T) (x : Fin N → ℕ) : IsProbabilityMeasure (M.productLaw t x) := by
  have (i : Fin N) := M.probability t (x i)
  unfold productLaw
  infer_instance

def productWindow {N : ℕ} (t : T) : Set (Fin N → ℕ) := {y | ∀ i, M.scales.inWindow t (y i)}
 theorem productWindow_measurable {N : ℕ} (t : T) : MeasurableSet (M.productWindow (N := N) t) :=
  (Set.to_countable _).measurableSet

noncomputable def windowVectorLaw {N : ℕ} (t : T) (x : Fin N → ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  ((M.productLaw t x).restrict (M.productWindow t)).map (stationaryVector M.scales M.family.phase t)
instance windowVectorLaw_finite {N : ℕ} (t : T) (x : Fin N → ℕ) : IsFiniteMeasure (M.windowVectorLaw t x) := by
  unfold windowVectorLaw
  infer_instance

 theorem windowVectorLaw_integral {N : ℕ} (t : T) (x : Fin N → ℕ)
    (f : EuclideanSpace ℝ (Fin N) → ℂ) (hf : Measurable f) :
    (∫ y, windowObservable M.scales M.family.phase f t y ∂M.productLaw t x) =
      ∫ v, f v ∂M.windowVectorLaw t x := by
  rw [windowVectorLaw, integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable,
    ← integral_indicator (M.productWindow_measurable t)]
  congr 1
  funext y
  classical
  simp [windowObservable, productWindow, Set.indicator]

 theorem window_moment {N : ℕ} (x : Fin N → ℕ) (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      Integrable (fun v => ‖v‖ ^ p) (M.windowVectorLaw t x) ∧
      (∫ v, ‖v‖ ^ p ∂M.windowVectorLaw t x) ≤ C := by
  obtain ⟨d, hd, hlin⟩ := M.linear_lower
  obtain ⟨T₀, ht⟩ := stationary_window_moments M.moment M.scales M.family.phase M.stationary M.mean_tendsto
    (fun t m => (M.moment_slope t m).symm)
    ⟨d, hd, by simpa only [M.moment_clock] using hlin⟩ _ p hp
  obtain ⟨C, hC, ht⟩ := ht x
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with t ht₀
  have (i : Fin N) := M.probability t (x i)
  have hP : HasCoordinateLaws (M.productLaw t x) id (fun i => M.moment.law t (x i)) := by
    rw [M.moment_law]
    exact HasCoordinateLaws.pi _
  obtain ⟨hi, hb⟩ := ht t ht₀ (M.productLaw t x) id hP
  have he : (M.productWindow (N := N) t).indicator (fun y : Fin N → ℕ => ‖stationaryVector M.scales M.family.phase t y‖ ^ p) =
      windowMoment M.scales M.family.phase p t := by
    classical
    funext y
    simp [windowMoment, productWindow, Set.indicator]
  have hiOn : IntegrableOn (fun y => ‖stationaryVector M.scales M.family.phase t y‖ ^ p) (M.productWindow t) (M.productLaw t x) := by
    apply (integrable_indicator_iff (M.productWindow_measurable t)).mp
    simpa only [he, id_eq] using hi
  have hm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin N) => ‖v‖ ^ p) (M.windowVectorLaw t x) := by fun_prop
  have hiMap : Integrable (fun v => ‖v‖ ^ p) (M.windowVectorLaw t x) :=
    (integrable_map_measure hm (measurable_of_countable _).aemeasurable).mpr hiOn
  refine ⟨hiMap, ?_⟩
  rw [windowVectorLaw, integral_map (measurable_of_countable _).aemeasurable hm,
    ← integral_indicator (M.productWindow_measurable t), he]
  exact hb

 theorem productWindow_bad {N : ℕ} (x : Fin N → ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop, (M.productLaw t x).real (M.productWindow t)ᶜ ≤ B * M.scales.gamma t := by
  choose B hB ht using (fun i : Fin N => M.exceptional_probability (x i))
  have hsum : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
  refine ⟨(∑ i, B i) + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_all.mpr ht, M.scales.gamma_pos_eventually M.mean_tendsto] with t ht hγ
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
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hcoord i).trans_le (ht i))
  rw [← Finset.sum_mul] at hh
  apply hh.trans
  nlinarith

 theorem cutoff_complement_bound {N : ℕ} (t : T) (x : Fin N → ℕ)
    (f : EuclideanSpace ℝ (Fin N) → ℂ) (hf : Measurable f) (B : ℝ) (hb : ∀ v, ‖f v‖ ≤ B) :
    ‖(∫ v, f v ∂M.vectorLaw t x) - ∫ v, f v ∂M.windowVectorLaw t x‖ ≤
      B * (M.productLaw t x).real (M.productWindow t)ᶜ := by
  have hi : Integrable (fun y => f (stationaryVector M.scales M.family.phase t y)) (M.productLaw t x) :=
    (integrable_const B).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun y => hb _)
  rw [vectorLaw, windowVectorLaw, integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable,
    integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable]
  change ‖(∫ y, f (stationaryVector M.scales M.family.phase t y) ∂M.productLaw t x) -
    ∫ y in M.productWindow t, f (stationaryVector M.scales M.family.phase t y) ∂M.productLaw t x‖ ≤ _
  rw [← integral_add_compl (M.productWindow_measurable t) hi, add_sub_cancel_left]
  apply (norm_integral_le_integral_norm _).trans
  have hiN : IntegrableOn (fun y => ‖f (stationaryVector M.scales M.family.phase t y)‖) (M.productWindow t)ᶜ (M.productLaw t x) := hi.norm.integrableOn
  have hh := integral_mono hiN (integrable_const B) (fun y => hb (stationaryVector M.scales M.family.phase t y))
  rw [setIntegral_const, smul_eq_mul] at hh
  exact hh.trans_eq (mul_comm _ _)

end CollisionTail.GaussianModel
