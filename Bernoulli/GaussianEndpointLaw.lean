module
public import Bernoulli.GaussianFourierComparison

/-! The actual endpoint vector law and its verified characteristic function. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal RealInnerProductSpace
namespace CollisionTail.GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

noncomputable def vectorLaw {N : ℕ} (t : T) (x : Fin N → ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  (Measure.pi (fun i => M.law t (x i))).map (stationaryVector M.scales M.family.phase t)

instance vectorLaw_probability {N : ℕ} (t : T) (x : Fin N → ℕ) : IsProbabilityMeasure (M.vectorLaw t x) := by
  have (i : Fin N) := M.probability t (x i)
  unfold vectorLaw
  infer_instance

 theorem vectorLaw_charFun {N : ℕ} (t : T) (x : Fin N → ℕ) (u : EuclideanSpace ℝ (Fin N)) :
    charFun (M.vectorLaw t x) u = M.jointCharacteristic t x u := by
  rw [charFun_apply, vectorLaw, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  unfold jointCharacteristic
  apply integral_congr_ae
  filter_upwards with y
  congr 1
  have he : ⟪stationaryVector M.scales M.family.phase t y, u⟫ =
      ∑ i, u i * (stationaryShift M.scales M.family.phase t (y i)).re := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, stationaryVector]
  rw [he]
  ring

/-- The full endpoint vector law satisfies the growing-frequency Gaussian
characteristic-function estimate used by the smoothing argument. -/
 theorem vectorLaw_charFun_growing {N : ℕ} (x : Fin N → ℕ) :
    ∀ᶠ t in atTop, ∀ u : EuclideanSpace ℝ (Fin N), ‖u‖ ≤ M.scales.gaussianFrequency t →
      ‖charFun (M.vectorLaw t x) u - charFun (standardGaussianMeasure N) u‖ ≤
        (N : ℝ) * M.scales.gamma t ^ (1 / 4 : ℝ) := by
  filter_upwards [M.joint_characteristic_growing_ball x] with t ht u hu
  rw [M.vectorLaw_charFun, standardGaussianMeasure_charFun]
  have he : Complex.exp (-((‖u‖ : ℝ) : ℂ) ^ 2 / 2) = ((Real.exp (-‖u‖ ^ 2 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [he]
  exact ht u hu

end CollisionTail.GaussianModel
