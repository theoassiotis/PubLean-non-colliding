module
public import Bernoulli.KilledExtensionComparison
public import Bernoulli.StationaryPaperSelection

/-! The literal real-valued Proposition 3.10, using the paper's meromorphic
stationary equation with poles excluded and the independently killed weights. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Complex Set Filter
open scoped Topology NNReal
namespace CollisionTail

noncomputable def gaussianChamberExpectationReal {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(N : ℝ) / 2) *
    ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)

theorem gaussianChamberExpectation_ofReal {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    gaussianChamberExpectation F = (gaussianChamberExpectationReal F : ℂ) := by
  simp only [gaussianChamberExpectation, gaussianChamberExpectationReal,
    ← Complex.ofReal_mul, integral_complex_ofReal]

namespace KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : KarlinMcGregorModel T)

noncomputable def killedExpectationReal {N : ℕ} (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (t : T) (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ y, M.killedDensity t x y * F (V t y) ∂M.toGaussianModel.productLaw t x

theorem killedExpectationWith_ofReal {N : ℕ} (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (t : T) (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    M.killedExpectationWith V t x F = (M.killedExpectationReal V t x F : ℂ) := by
  simp only [killedExpectationWith, killedObservableWith, killedExpectationReal,
    ← Complex.ofReal_mul, integral_complex_ofReal]

theorem killedExpectationReal_eq_sum {N : ℕ} (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (t : T) (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (hF : ∀ u, ‖F u‖ ≤ B) :
    M.killedExpectationReal V t x F = ∑' y : Fin N → ℕ, M.killed t x y * F (V t y) := by
  have hi : Integrable (fun y => M.killedDensity t x y * F (V t y)) (M.toGaussianModel.productLaw t x) := by
    have hh := (M.killedObservableWith_integrable V t x F B hF).re
    change Integrable (fun y => ((M.killedDensity t x y : ℂ) * (F (V t y) : ℂ)).re)
      (M.toGaussianModel.productLaw t x) at hh
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] using hh
  rw [killedExpectationReal, integral_countable hi]
  apply tsum_congr
  intro y
  rw [smul_eq_mul, ← mul_assoc, M.killedDensity_mass]

theorem proposition_3_10_real_with [NoMaxOrder T] {N : ℕ}
    (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N))
    (hV : ∀ᶠ t in atTop, ∀ y, (∀ i, M.scales.inWindow t (y i)) →
      V t y = stationaryVector M.scales M.family.phase t y)
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : T, ∃ C : ℝ, 0 < C ∧ ∀ t > T₀,
      0 < M.scales.sigma t ∧
      |M.killedExpectationReal V t x F /
          (h M.scales.spatial.rate x * M.scales.sigma t ^ (-(collisionDegree N : ℝ))) -
        gaussianChamberExpectationReal F| ≤ C * M.scales.psiG t := by
  obtain ⟨T₀, C, hC, ht⟩ := M.proposition_3_10_with V hV x hx F B L hB hF hL
  refine ⟨T₀, C, hC, fun t hT => ?_⟩
  obtain ⟨hσ, _, hb⟩ := ht t hT
  refine ⟨hσ, ?_⟩
  rw [M.leadingScale_eq_rpow t x hσ, M.killedExpectationWith_ofReal,
    gaussianChamberExpectation_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

end KarlinMcGregorModel

/-- Proposition 3.10, equation (240), continuous time, with the paper's
pole-excluding stationary coordinates and the real absolute-value bound. -/
theorem Spatial.proposition_3_10_paper (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < (E.scales C).sigma t ∧
      |(E.karlinMcGregorModel C).killedExpectationReal (E.paperStationaryVector C) t x F /
          (h E.rate x * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))) -
        gaussianChamberExpectationReal F| ≤ K * (E.scales C).psiG t :=
  (E.karlinMcGregorModel C).proposition_3_10_real_with (E.paperStationaryVector C)
    (E.paperStationaryVector_agrees C) x hx F B L hB hF hL

theorem Discrete.proposition_3_10_paper (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      0 < (E.scales C).sigma t ∧
      |(E.karlinMcGregorModel C).killedExpectationReal (E.paperStationaryVector C) t x F /
          (h E.rate x * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))) -
        gaussianChamberExpectationReal F| ≤ K * (E.scales C).psiG t :=
  (E.karlinMcGregorModel C).proposition_3_10_real_with (E.paperStationaryVector C)
    (E.paperStationaryVector_agrees C) x hx F B L hB hF hL

end CollisionTail
