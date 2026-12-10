module
public import Bernoulli.SurvivalMass
public import Bernoulli.PureBirthIndependence
public import Bernoulli.MixedEndpointProbability

/-! The independently killed endpoint weights are dominated by the actual
independent endpoint distribution and vanish outside the strict chamber. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable
namespace WeightedPaths

theorem term_le_unrestricted {S A : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (initial : S → Prop) (safe : ℕ → S → S → Prop)
    (embed : A → S) {n : ℕ} (r : ℕ) (x y : S) (p : Bernoulli.History A n) :
    term W initial safe embed r x y p ≤ term W (fun _ => True) (fun _ _ _ => True) embed r x y p := by
  have htrue : Survives (fun _ => True) (fun _ _ _ => True) embed r x p :=
    (survives_iff_updates _ _ _ _ _ _).mpr ⟨trivial, fun _ _ => trivial⟩
  by_cases he : endpoint embed x p = y
  · simp only [term, he, true_and, htrue, ite_true]
    split_ifs
    · exact le_rfl
    · exact weight_nonneg W hW embed r x p
  · simp only [term, he, false_and, ite_false, le_refl]

theorem eventLaw_le_endpoint {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (hrow : ∀ r x, ∑' z, ENNReal.ofReal (W r x z) = 1)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (r n : ℕ) (x y : S) :
    eventLaw W hW hrow initial safe r n x y true ≤
      ((pathLaw W hW hrow r n x).map (endpoint id x)) y := by
  rw [eventLaw_apply_true, PMF.map_apply]
  apply tsum_le_tsum
  intro p
  change ENNReal.ofReal (term W initial safe id r x y p) ≤
    if y = endpoint id x p then (pathLaw W hW hrow r n x) p else 0
  by_cases he : endpoint id x p = y
  · rw [ite_eq_left he.symm]
    change ENNReal.ofReal (term W initial safe id r x y p) ≤ ENNReal.ofReal (weight W id r x p)
    simp only [term, he, true_and]
    split_ifs
    · exact le_rfl
    · simp only [ENNReal.ofReal_zero]
      exact (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (weight W id r x p) from bot_le)
  · simp only [term, he, false_and, ite_false, ENNReal.ofReal_zero, zero_le]

theorem term_zero_of_endpoint_not_initial {S A : Type} (W : ℕ → S → S → ℝ)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (embed : A → S)
    {n : ℕ} (r : ℕ) (x y : S) (hy : ¬initial y) (p : Bernoulli.History A n) :
    term W initial safe embed r x y p = 0 := by
  have hn : ¬(endpoint embed x p = y ∧ Survives initial safe embed r x p) := by
    rintro ⟨he, hs⟩
    exact hy (he ▸ (survives_iff_updates initial safe embed r x p).mp hs |>.1)
  simp only [term, ite_eq_right hn]

end WeightedPaths
namespace Mixed

noncomputable def boundedIndependent (E : Environment) {N : ℕ} (B r n : ℕ) (x y : Config N) : ℝ :=
  WeightedPaths.total (independentStep E) (fun _ => True) (fun _ _ _ => True) (embedConfig B) r n x y

theorem boundedIndependent_eq_product (E : Environment) {N : ℕ} (B r n : ℕ) (x y : Config N) :
    boundedIndependent E B r n x y = ∏ i, boundedKernel E B r n (x i) (y i) := by
  induction n generalizing r x with
  | zero =>
    simp only [boundedIndependent, WeightedPaths.total_zero, and_true, boundedKernel_zero]
    by_cases h : x = y
    · subst y; simp
    · rw [ite_eq_right h]
      symm
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by simpa only [funext_iff, not_forall] using h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  | succ n ih =>
    simp only [boundedIndependent, WeightedPaths.total_succ, ite_true]
    change (∑ z : Fin N → Fin B, independentStep E r x (embedConfig B z) *
      boundedIndependent E B (r + 1) n (embedConfig B z) y) = _
    simp only [ih, independentStep, embedConfig, boundedKernel_succ, Fintype.prod_sum,
      Finset.prod_mul_distrib]

theorem killed_le_product (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N) :
    killed E r n x y ≤ ∏ i, kernel E r n (x i) (y i) := by
  let B := (∑ i, y i) + 1
  have hy (i : Fin N) : y i < B := by
    have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (y j)) (Finset.mem_univ i)
    dsimp [B]
    omega
  rw [killed_eq_bounded E B r n x y hy]
  have hh : boundedKilled E B r n x y ≤ boundedIndependent E B r n x y := by
    apply Finset.sum_le_sum
    intro p _
    exact WeightedPaths.term_le_unrestricted _ (independentStep_nonneg E) _ _ _ _ _ _ _
  apply hh.trans_eq
  rw [boundedIndependent_eq_product]
  apply Finset.prod_congr rfl
  intro i _
  exact (kernel_eq_bounded E B r n (x i) (y i) (hy i)).symm

theorem killed_zero_outside_chamber (E : Environment) {N : ℕ} (r n : ℕ)
    (x y : Config N) (hy : ¬StrictMono y) : killed E r n x y = 0 := by
  unfold killed WeightedPaths.full
  simp only [WeightedPaths.term_zero_of_endpoint_not_initial _ _ _ _ _ _ _ hy, tsum_zero]

end Mixed
namespace PureBirth

theorem killed_le_product (E : Environment) {N : ℕ} (t : ℝ≥0) (x y : Config N) :
    killed E t x y ≤ ∏ i, kernel E t (x i) (y i) := by
  have hh : killedLaw E t x y {true} ≤ jointLaw E t x {y} := by
    rw [killedLaw, jointLaw, Measure.sum_apply _ (measurableSet_singleton true),
      Measure.sum_apply _ (measurableSet_singleton y)]
    apply tsum_le_tsum
    intro n
    simp only [smul_apply, smul_eq_mul, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    apply mul_le_mul' le_rfl
    exact WeightedPaths.eventLaw_le_endpoint (fun _ => scanStep E) (fun _ => scanStep_nonneg E)
      (fun _ => scanStep_total_ennreal E) StrictMono (fun _ z z' => StrictMono z ∧ StrictMono z') 0 n x y
  have h := ENNReal.toReal_mono (measure_ne_top (jointLaw E t x) {y}) hh
  exact h.trans_eq (jointLaw_real_singleton E t x y)

theorem killed_zero_outside_chamber (E : Environment) {N : ℕ} (t : ℝ≥0)
    (x y : Config N) (hy : ¬StrictMono y) : killed E t x y = 0 := by
  have hh : killedLaw E t x y {true} = 0 := by
    rw [killedLaw, Measure.sum_apply _ (measurableSet_singleton true)]
    apply tsum_eq_zero_iff.mpr
    intro n
    simp only [smul_apply, smul_eq_mul, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
    have hz : killedEventLaw E n x y true = 0 := by
      rw [killedEventLaw, WeightedPaths.eventLaw_apply_true]
      simp only [WeightedPaths.term_zero_of_endpoint_not_initial _ _ _ _ _ _ _ hy,
        ENNReal.ofReal_zero, tsum_zero]
    rw [hz, mul_zero]
  simp only [killed, measureReal_def, hh, ENNReal.toReal_zero]

end PureBirth
