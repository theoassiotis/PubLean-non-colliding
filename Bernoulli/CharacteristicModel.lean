module
public import Bernoulli.CharacteristicExponential

/-! Complex spectral identities under the actual endpoint laws, for the
characteristic-function argument. All inputs below are instantiated in both regimes. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

structure CharacteristicModel (T : Type) [SemilatticeSup T] [Nonempty T]
    extends LocalizationModel T where
  complex_integrable : ∀ t x w, ‖w‖ < scales.spatial.bounds.Rminus →
    Integrable (fun m => rho scales.spatial.rate m w) (law t x)
  complex_eigenfunction : ∀ t x w, ‖w‖ < scales.spatial.bounds.Rminus →
    (∫ m, rho scales.spatial.rate m w ∂law t x) = rho scales.spatial.rate x w * spectral t w
  complex_phase_exp : ∀ t m w, ‖w‖ < scales.spatial.bounds.Rminus →
    Complex.exp (family.phase t m w) = spectral t w / rho scales.spatial.rate (m + 1) w

noncomputable def Spatial.characteristicModel (E : Spatial) (C : Cesaro E.rate) :
    CharacteristicModel ℝ≥0 where
  toLocalizationModel := E.localizationModel C
  complex_integrable := fun t x w _ => PureBirth.rho_integrable E.toPureBirth t x w
  complex_eigenfunction := fun t x w _ => PureBirth.proposition_3_1 E.toPureBirth t x w
  complex_phase_exp := by
    intro t m w hw
    change ‖w‖ < E.bounds.Rminus at hw
    exact E.exp_phase t m (by simpa only [mem_ball_iff_norm, sub_zero] using hw)

noncomputable def Discrete.characteristicModel (E : Discrete) (C : Cesaro E.rate) :
    CharacteristicModel ℕ where
  toLocalizationModel := E.localizationModel C
  complex_integrable := by
    intro t x w hw
    change ‖w‖ < E.bounds.Rminus at hw
    exact Mixed.rho_integrable E.toMixed 0 t x w E.bounds.L E.bounds.B₁ E.bounds.U E.bounds.U_pos
      (fun k => (E.rate_lower k).le) (fun k => (E.rate_upper k).le) (fun k => (E.beta_upper k).le)
      (E.bounds.small_in_spectralDisk hw)
  complex_eigenfunction := by
    intro t x w hw
    change ‖w‖ < E.bounds.Rminus at hw
    simpa only [Discrete.localizationModel, Mixed.spectralProduct, Nat.zero_add, Discrete.scales, Discrete.toMixed] using
      Mixed.proposition_3_1 E.toMixed t x w E.bounds.L E.bounds.B₁ E.bounds.U E.bounds.U_pos
        (fun k => (E.rate_lower k).le) (fun k => (E.rate_upper k).le) (fun k => (E.beta_upper k).le)
        (E.bounds.small_in_spectralDisk hw)
  complex_phase_exp := by
    intro t m w hw
    change ‖w‖ < E.bounds.Rminus at hw
    exact E.exp_phase t m (by simpa only [mem_ball_iff_norm, sub_zero] using hw)

namespace CharacteristicModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : CharacteristicModel T)

 theorem spectral_ne_zero (t : T) (w : ℂ) (hw : ‖w‖ < M.scales.spatial.bounds.Rminus) :
    M.spectral t w ≠ 0 := by
  have hh := Complex.exp_ne_zero (M.family.phase t 0 w)
  rw [M.complex_phase_exp t 0 w hw] at hh
  exact (div_ne_zero_iff.mp hh).1

noncomputable def weight (t : T) (w : ℂ) (m : ℕ) : ℂ :=
  rho M.scales.spatial.rate m w / M.spectral t w

 theorem weight_integrable (t : T) (x : ℕ) (w : ℂ)
    (hw : ‖w‖ < M.scales.spatial.bounds.Rminus) : Integrable (M.weight t w) (M.law t x) :=
  (M.complex_integrable t x w hw).div_const _

 theorem weight_expectation (t : T) (x : ℕ) (w : ℂ)
    (hw : ‖w‖ < M.scales.spatial.bounds.Rminus) :
    (∫ m, M.weight t w m ∂M.law t x) = rho M.scales.spatial.rate x w := by
  unfold weight
  rw [integral_div, M.complex_eigenfunction t x w hw,
    mul_div_cancel_right₀ _ (M.spectral_ne_zero t w hw)]

/-- Exact exponent identity, retaining the terminal spatial factor. -/
 theorem weight_phase (t : T) (m : ℕ) (w : ℂ)
    (hw : ‖w‖ < M.scales.spatial.bounds.Rminus) :
    M.weight t w m = Complex.exp (-M.family.phase t m w) /
      (1 - w / (M.scales.spatial.rate m : ℂ)) := by
  have hh := Complex.exp_ne_zero (M.family.phase t m w)
  rw [M.complex_phase_exp t m w hw] at hh
  have hr := (div_ne_zero_iff.mp hh).2
  rw [rho_succ] at hr
  have hf := (mul_ne_zero_iff.mp hr).2
  rw [Complex.exp_neg, M.complex_phase_exp t m w hw, inv_div, rho_succ]
  unfold weight
  field_simp

end CharacteristicModel
end CollisionTail
