import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Bernoulli.CharacteristicPolynomial
import Bernoulli.ScaleRegimes
import Bernoulli.SurvivalMass
import Bernoulli.Theorem113Paper

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set Inhomogeneous
open scoped Topology NNReal ENNReal
namespace CollisionTail

namespace PaperCheck

theorem spatialCollisionTail (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |PureBirth.survivalProbability E.toPureBirth t x - ((N.factorial : ℝ)⁻¹ * ∏ i : Fin N,
          Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2) / Real.Gamma (3 / 2)) * h E.rate x *
        (E.scales C).sigma t ^ (-((∑ i : Fin N, i.val : ℕ) : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-((∑ i : Fin N, i.val : ℕ) : ℝ)) * (E.scales C).psiG t := by
  simpa only [collisionConstant, collisionDegree] using
    (@Spatial.theorem_1_13_paper E C N x hx)

theorem discreteCollisionTail (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |Mixed.survivalProbability E.toMixed 0 t x - ((N.factorial : ℝ)⁻¹ * ∏ i : Fin N,
          Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2) / Real.Gamma (3 / 2)) * h E.rate x *
        (E.scales C).sigma t ^ (-((∑ i : Fin N, i.val : ℕ) : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-((∑ i : Fin N, i.val : ℕ) : ℝ)) * (E.scales C).psiG t := by
  simpa only [collisionConstant, collisionDegree] using
    (@Discrete.theorem_1_13_paper E C N x hx)

end PaperCheck
end CollisionTail
