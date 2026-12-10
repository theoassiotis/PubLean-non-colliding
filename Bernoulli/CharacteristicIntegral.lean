module
public import Bernoulli.CharacteristicSquareMoment

/-! Integral assembly of the endpoint and exceptional-set characteristic
function estimates, without an exponential-moment hypothesis on the error. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem characteristic_integral_comparison (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (Z Y : ℕ → ℂ) (A : Set ℕ) (ε B D K g : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 0 ≤ K)
    (hZ : Integrable Z μ) (hY : Integrable Y μ)
    (hZsq : Integrable (fun m => ‖Z m‖ ^ 2) μ)
    (hsq : (∫ m, ‖Z m‖ ^ 2 ∂μ) ≤ D)
    (hYnorm : ∀ m, ‖Y m‖ ≤ K)
    (hbad : μ.real Aᶜ ≤ B * ε ^ 2)
    (hgood : (∫ m in A, ‖Z m - Y m‖ ∂μ) ≤ g) :
    ‖(∫ m, Z m ∂μ) - (∫ m, Y m ∂μ)‖ ≤ g + (D + B + K * B) * ε := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hi : Integrable (fun m => Z m - Y m) μ := by convert! hZ.sub hY using 1
  have hb := exceptional_integral_bound μ Z Aᶜ ε hε hZsq
  rw [integral_indicator hA.compl] at hb
  have hbadZ : (∫ m in Aᶜ, ‖Z m‖ ∂μ) ≤ (D + B) * ε := by
    have h₁ := mul_le_mul_of_nonneg_left hsq hε.le
    have h₂ : μ.real Aᶜ / ε ≤ B * ε := (div_le_iff₀ hε).mpr (by nlinarith [hbad])
    exact hb.2.trans (by nlinarith)
  have hbadY : (∫ m in Aᶜ, ‖Y m‖ ∂μ) ≤ K * B * ε := by
    have h₁ : (∫ m in Aᶜ, ‖Y m‖ ∂μ) ≤ ∫ _ in Aᶜ, K ∂μ :=
      integral_mono hY.norm.integrableOn (integrable_const K) hYnorm
    rw [setIntegral_const, smul_eq_mul] at h₁
    have h₂ : μ.real Aᶜ ≤ B * ε := by
      have hB : 0 ≤ B := by
        have hm := measureReal_nonneg (μ := μ) (s := Aᶜ)
        nlinarith [sq_pos_of_pos hε]
      have he : ε ^ 2 ≤ ε := by nlinarith
      exact hbad.trans (mul_le_mul_of_nonneg_left he hB)
    have h₃ := mul_le_mul_of_nonneg_left h₂ hK
    nlinarith
  have hiSum : Integrable (fun m => ‖Z m‖ + ‖Y m‖) μ := by
    convert! hZ.norm.add hY.norm using 1
  have hbadDiff : (∫ m in Aᶜ, ‖Z m - Y m‖ ∂μ) ≤ (D + B + K * B) * ε := by
    have h₁ : (∫ m in Aᶜ, ‖Z m - Y m‖ ∂μ) ≤ ∫ m in Aᶜ, (‖Z m‖ + ‖Y m‖) ∂μ :=
      integral_mono hi.norm.integrableOn hiSum.integrableOn
        (fun m => norm_sub_le (Z m) (Y m))
    rw [integral_add hZ.norm.integrableOn hY.norm.integrableOn] at h₁
    nlinarith
  rw [← integral_sub hZ hY]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_add_compl hA hi.norm]
  exact (add_le_add hgood hbadDiff)

end CollisionTail
