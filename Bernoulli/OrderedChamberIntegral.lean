module
public import Bernoulli.GrassmannOrderedIntegrals
public import Mathlib.Order.Fin.Tuple

/-! Fubini on the strict ordered chamber. The recursion uses the last
coordinate, so no permutation or unordered-chamber factor is suppressed. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Operator
namespace GaussianVandermonde

noncomputable def word {A : Type*} [Monoid A] (g : ℝ → A) {n : ℕ} (z : Fin n → ℝ) : A :=
  (List.ofFn fun i => g (z i)).prod

theorem word_snoc {A : Type*} [Monoid A] (g : ℝ → A) {n : ℕ} (z : Fin n → ℝ) (t : ℝ) :
    word g (Fin.snoc z t) = word g z * g t := by
  rw [word, List.ofFn_succ', List.prod_concat]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rfl

theorem word_continuous {A : Type*} [TopologicalSpace A] [Monoid A] [ContinuousMul A]
    {g : ℝ → A} (hc : Continuous g) (n : ℕ) : Continuous (word g (n := n)) := by
  have hh := continuous_list_prod (f := fun (i : Fin n) (z : Fin n → ℝ) => g (z i))
    (List.ofFn (fun i : Fin n => i)) (fun i _ => hc.comp (continuous_apply i))
  simpa only [List.map_ofFn, Function.comp_def] using! hh

theorem norm_word_le {A : Type*} [NormedRing A] [NormOneClass A]
    (g : ℝ → A) {n : ℕ} (z : Fin n → ℝ) :
    ‖word g z‖ ≤ ∏ i, ‖g (z i)‖ := by
  simpa only [word, List.map_ofFn, List.prod_ofFn, Function.comp_def] using
    List.norm_prod_le (List.ofFn fun i => g (z i))

theorem word_integrable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]
    {g : ℝ → A} (hi : Integrable g) (hc : Continuous g) (n : ℕ) :
    Integrable (word g (n := n)) := by
  have hh := Integrable.fintype_prod (ι := Fin n) (fun _ => hi.norm)
  exact hh.mono' (word_continuous hc n).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_word_le g))

def orderedBelow (n : ℕ) (b : ℝ) : Set (Fin n → ℝ) :=
  {z | StrictMono z ∧ ∀ i, z i < b}

theorem orderedBelow_measurable (n : ℕ) (b : ℝ) : MeasurableSet (orderedBelow n b) := by
  have hmono : MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
    unfold StrictMono
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  unfold orderedBelow
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact hmono.inter (MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i)
    (measurable_const : Measurable (fun _ : Fin n → ℝ => b)))

theorem orderedBelow_snoc {n : ℕ} (z : Fin n → ℝ) (t b : ℝ) :
    Fin.snoc z t ∈ orderedBelow (n + 1) b ↔ t < b ∧ z ∈ orderedBelow n t := by
  constructor
  · rintro ⟨hm, hb⟩
    refine ⟨by simpa using hb (Fin.last n), ?_, ?_⟩
    · intro i j hij
      simpa using hm (Fin.castSucc_lt_castSucc_iff.mpr hij)
    · intro i
      simpa using hm (Fin.castSucc_lt_last i)
  · rintro ⟨ht, hm, hz⟩
    constructor
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro j hij
        exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
      · intro i j
        refine Fin.lastCases ?_ ?_ j
        · intro _
          simpa using hz i
        · intro j hij
          simpa using hm (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using ht
      · intro j
        simpa using (hz j).trans ht

noncomputable def orderedIntegral {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Monoid A] (g : ℝ → A) (n : ℕ) (b : ℝ) : A := ∫ z in orderedBelow n b, word g z

theorem orderedIntegral_zero {N : ℕ} (f : ℝ → Space N) (b : ℝ) :
    orderedIntegral (curve f) 0 b = 1 := by
  rw [orderedIntegral, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
  simp [orderedBelow, StrictMono, word]

theorem orderedIntegral_succ {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormOneClass A] [CompleteSpace A] {g : ℝ → A}
    (hi : Integrable g) (hc : Continuous g) (n : ℕ) (b : ℝ) :
    orderedIntegral g (n + 1) b =
      ∫ t in Iio b, orderedIntegral g n t * g t := by
  let H : (Fin (n + 1) → ℝ) → A := (orderedBelow (n + 1) b).indicator (word g)
  have hH : Integrable H := (word_integrable hi hc (n + 1)).indicator (orderedBelow_measurable _ _)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have hcomp : Integrable (fun p : ℝ × (Fin n → ℝ) => H (e p)) :=
    he.integrable_comp_of_integrable hH
  rw [orderedIntegral, ← integral_indicator (orderedBelow_measurable _ _)]
  change (∫ z, H z) = _
  rw [← he.integral_comp' H]
  change (∫ p : ℝ × (Fin n → ℝ), H (e p) ∂volume.prod volume) = _
  rw [integral_prod _ hcomp, ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards with t
  have heval : ∀ z : Fin n → ℝ, e (t, z) = Fin.snoc z t := by
    intro z
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
  by_cases ht : t < b
  · rw [Set.indicator_of_mem ht]
    have hfun : (fun z : Fin n → ℝ => H (e (t, z))) =
        fun z => (orderedBelow n t).indicator (word g) z * g t := by
      funext z
      rw [heval]
      dsimp [H]
      by_cases hz : z ∈ orderedBelow n t
      · rw [Set.indicator_of_mem ((orderedBelow_snoc z t b).mpr ⟨ht, hz⟩),
          Set.indicator_of_mem hz, word_snoc]
      · rw [Set.indicator_of_notMem (by simpa only [orderedBelow_snoc, ht, true_and] using hz),
          Set.indicator_of_notMem hz, zero_mul]
    rw [hfun, integral_mul_const_of_integrable
      ((word_integrable hi hc n).indicator (orderedBelow_measurable _ _)),
      integral_indicator (orderedBelow_measurable _ _)]
    rfl
  · rw [Set.indicator_of_notMem ht]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    rw [heval]
    exact Set.indicator_of_notMem (by simp only [orderedBelow_snoc, ht, false_and, not_false_eq_true]) _

theorem orderedIntegral_eq_primitive {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (n : ℕ) (b : ℝ) :
    orderedIntegral (curve f) n b = orderedPrimitive f n b := by
  induction n generalizing b with
  | zero => exact orderedIntegral_zero f b
  | succ n ih =>
    rw [orderedIntegral_succ (curve_integrable hf) (curve_continuous hc), orderedPrimitive]
    simp_rw [ih]
    exact integral_Iic_eq_integral_Iio.symm

end GaussianVandermonde
