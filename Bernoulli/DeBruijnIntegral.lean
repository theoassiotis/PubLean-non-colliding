module
public import Bernoulli.OrderedChamberIntegral

/-! A basis-free de Bruijn integration identity in finite matrices.
The determinant integral is over the strict ordered chamber with Lebesgue
measure, including dimensions zero and one. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Operator
namespace GaussianVandermonde

def upperBox (n : ℕ) (b : ℝ) : Set (Fin n → ℝ) := {z | ∀ i, z i < b}

theorem upperBox_measurable (n : ℕ) (b : ℝ) : MeasurableSet (upperBox n b) := by
  unfold upperBox
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i)
    (measurable_const : Measurable (fun _ : Fin n → ℝ => b))

theorem upperBox_aecover (n : ℕ) : AECover (volume : Measure (Fin n → ℝ)) atTop (upperBox n) where
  measurableSet := upperBox_measurable n
  ae_eventually_mem := by
    filter_upwards with z
    exact Filter.eventually_all.mpr (fun i => eventually_gt_atTop (z i))

theorem orderedIntegral_tendsto {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormOneClass A] {g : ℝ → A} (hi : Integrable g) (hc : Continuous g) (n : ℕ) :
    Tendsto (orderedIntegral g n) atTop
      (𝓝 (∫ z in {z : Fin n → ℝ | StrictMono z}, word g z)) := by
  have hh := ((upperBox_aecover n).mono (Measure.restrict_le_self
    (s := {z : Fin n → ℝ | StrictMono z}))).integral_tendsto_of_countably_generated
      (word_integrable hi hc n).integrableOn
  apply hh.congr'
  filter_upwards with b
  rw [Measure.restrict_restrict (upperBox_measurable n b)]
  have hs : upperBox n b ∩ {z : Fin n → ℝ | StrictMono z} = orderedBelow n b := by
    ext z
    exact and_comm
  rw [hs]
  rfl

theorem matrix_chamber_even {m : ℕ} {f : ℝ → Space (2 * m)}
    (hf : Integrable f) (hc : Continuous f) :
    (∫ z in {z : Fin (2 * m) → ℝ | StrictMono z}, word (curve f) z) =
      (m.factorial : ℝ)⁻¹ • (∫ t, primitive f t * curve f t) ^ m := by
  have hL := orderedIntegral_tendsto (curve_integrable hf) (curve_continuous hc) (2 * m)
  have hR := ((leftPrimitive_tendsto_top (primitive_curve_integrable hf hc)).pow m).const_smul
    ((m.factorial : ℝ)⁻¹)
  apply tendsto_nhds_unique hL
  convert! hR using 1
  funext b
  rw [orderedIntegral_eq_primitive hf hc, (orderedPrimitive_even_odd hf hc m).1]
  rfl

theorem matrix_chamber_odd {m : ℕ} {f : ℝ → Space (2 * m + 1)}
    (hf : Integrable f) (hc : Continuous f) :
    (∫ z in {z : Fin (2 * m + 1) → ℝ | StrictMono z}, word (curve f) z) =
      ((m.factorial : ℝ)⁻¹ • (∫ t, primitive f t * curve f t) ^ m) * (∫ t, curve f t) := by
  have hL := orderedIntegral_tendsto (curve_integrable hf) (curve_continuous hc) (2 * m + 1)
  have hR := (((leftPrimitive_tendsto_top (primitive_curve_integrable hf hc)).pow m).const_smul
    ((m.factorial : ℝ)⁻¹)).mul (leftPrimitive_tendsto_top (curve_integrable hf))
  apply tendsto_nhds_unique hL
  convert! hR using 1
  funext b
  rw [orderedIntegral_eq_primitive hf hc, (orderedPrimitive_even_odd hf hc m).2]
  rfl

theorem determinant_chamber_eq_volume {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) :
    (∫ z in {z : Fin N → ℝ | StrictMono z}, (Matrix.of fun i j => f (z i) j).det) =
      volumeCLM N (∫ z in {z : Fin N → ℝ | StrictMono z}, word (curve f) z) := by
  rw [← (volumeCLM N).integral_comp_comm
    (word_integrable (curve_integrable hf) (curve_continuous hc) N).integrableOn]
  apply integral_congr_ae
  filter_upwards with z
  exact (volumeCLM_creation_product N (fun i => f (z i))).symm

/-- Even-dimensional de Bruijn identity, without an assumed Pfaffian theorem. -/
theorem deBruijn_even {m : ℕ} {f : ℝ → Space (2 * m)}
    (hf : Integrable f) (hc : Continuous f) :
    (∫ z in {z : Fin (2 * m) → ℝ | StrictMono z}, (Matrix.of fun i j => f (z i) j).det) =
      volumeCLM (2 * m) ((m.factorial : ℝ)⁻¹ • (∫ t, primitive f t * curve f t) ^ m) := by
  rw [determinant_chamber_eq_volume hf hc, matrix_chamber_even hf hc]

/-- Odd-dimensional de Bruijn identity, including the single-particle case. -/
theorem deBruijn_odd {m : ℕ} {f : ℝ → Space (2 * m + 1)}
    (hf : Integrable f) (hc : Continuous f) :
    (∫ z in {z : Fin (2 * m + 1) → ℝ | StrictMono z}, (Matrix.of fun i j => f (z i) j).det) =
      volumeCLM (2 * m + 1)
        (((m.factorial : ℝ)⁻¹ • (∫ t, primitive f t * curve f t) ^ m) * (∫ t, curve f t)) := by
  rw [determinant_chamber_eq_volume hf hc, matrix_chamber_odd hf hc]

end GaussianVandermonde
