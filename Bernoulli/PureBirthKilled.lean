module

public import Bernoulli.PureBirthMinor

/-! Exact truncation of the independently killed Poissonized histories. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped NNReal Matrix.Norms.Operator

namespace PureBirth

noncomputable def boundedSkeleton (E : Environment) {N : ℕ} (B r n : ℕ) (x y : Config N) : ℝ :=
  WeightedPaths.total (fun _ => scanStep E) StrictMono
    (fun _ z z' => StrictMono z ∧ StrictMono z') (Mixed.embedConfig B) r n x y

theorem skeleton_hasSum_bounded (E : Environment) {N : ℕ} (B r n : ℕ)
    (x y : Config N) (hy : ∀ i, y i < B) :
    HasSum (fun p : Bernoulli.History (Config N) n =>
      WeightedPaths.term (fun _ => scanStep E) StrictMono
        (fun _ z z' => StrictMono z ∧ StrictMono z') id r x y p)
      (boundedSkeleton E B r n x y) := by
  apply WeightedPaths.full_hasSum_total _ _ _ (fun _ => scanStep_mono E) _
    (Mixed.embedConfig_injective B)
  intro z hzy
  exact ⟨fun i => ⟨z i, (hzy i).trans_lt (hy i)⟩, rfl⟩

theorem boundedSkeleton_succ (E : Environment) {N : ℕ} (B r n : ℕ)
    (x y : Config N) (hx : StrictMono x) :
    boundedSkeleton E B r (n + 1) x y =
      ∑ z : Chamber N B, scanStep E x (natConfig z) *
        boundedSkeleton E B (r + 1) n (natConfig z) y := by
  simp only [boundedSkeleton, WeightedPaths.total_succ, hx, true_and]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro z hz
    have hn : ¬ StrictMono z := fun h => hz ⟨⟨z, h⟩, rfl⟩
    have hs : ¬ StrictMono (Mixed.embedConfig B z) := hn
    simp [hs]
  · intro z
    simp only [show StrictMono (Mixed.embedConfig B z.val) from z.property, ↓reduceIte]
    rfl

theorem boundedSkeleton_pow (E : Environment) (N B r n : ℕ) (x y : Chamber N B) :
    boundedSkeleton E B r n (natConfig x) (natConfig y) = (chamberStep E N B ^ n) x y := by
  induction n generalizing r x with
  | zero =>
    have hx : StrictMono (natConfig x) := x.property
    have he : natConfig x = natConfig y ↔ x = y := by
      constructor
      · intro h
        apply Subtype.ext
        funext i
        exact Fin.ext (congrFun h i)
      · rintro rfl
        rfl
    simp [boundedSkeleton, hx, Matrix.one_apply, he]
  | succ n ih =>
    have hx : StrictMono (natConfig x) := x.property
    calc
      _ = ∑ z : Chamber N B, scanStep E (natConfig x) (natConfig z) *
          boundedSkeleton E B (r + 1) n (natConfig z) (natConfig y) :=
        boundedSkeleton_succ E B r n _ _ hx
      _ = ∑ z : Chamber N B, chamberStep E N B x z * (chamberStep E N B ^ n) z y := by
        apply Finset.sum_congr rfl
        intro z _
        rw [ih]
        rfl
      _ = _ := by rw [pow_succ', Matrix.mul_apply]

/-- The Boolean event is precisely the independently specified path sum. -/
theorem killedEventLaw_apply_true (E : Environment) {N : ℕ} (B n : ℕ)
    (x y : Config N) (hy : ∀ i, y i < B) :
    killedEventLaw E n x y true = ENNReal.ofReal (boundedSkeleton E B 0 n x y) := by
  rw [killedEventLaw, WeightedPaths.eventLaw_apply_true]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun p => WeightedPaths.term_nonneg (fun _ => scanStep E) (fun _ => scanStep_nonneg E)
      StrictMono (fun _ z z' => StrictMono z ∧ StrictMono z') id 0 x y p)
    (skeleton_hasSum_bounded E B 0 n x y hy).summable).symm.trans
      (congrArg ENNReal.ofReal (skeleton_hasSum_bounded E B 0 n x y hy).tsum_eq)

theorem killed_hasSum (E : Environment) {N : ℕ} (B : ℕ) (t : ℝ≥0)
    (x y : Config N) (hy : ∀ i, y i < B) :
    HasSum (fun n => poissonWeight (jointClock E N * t) n * boundedSkeleton E B 0 n x y)
      (killed E t x y) := by
  have he : (∑' n, ENNReal.ofReal (poissonWeight (jointClock E N * t) n) *
      ENNReal.ofReal (boundedSkeleton E B 0 n x y)) = killedLaw E t x y {true} := by
    simp only [killedLaw, Measure.sum_apply _ (measurableSet_singleton true), smul_apply,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
      killedEventLaw_apply_true E B _ _ _ hy, smul_eq_mul]
  have hsum : (∑' n, ENNReal.ofReal (poissonWeight (jointClock E N * t) n) *
      ENNReal.ofReal (boundedSkeleton E B 0 n x y)) ≠ ⊤ := by
    rw [he]
    exact measure_ne_top _ _
  have h := ENNReal.hasSum_toReal hsum
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hsum), he] at h
  have hn (n : ℕ) : 0 ≤ boundedSkeleton E B 0 n x y := by
    apply Finset.sum_nonneg
    intro p _
    exact WeightedPaths.term_nonneg (fun _ => scanStep E) (fun _ => scanStep_nonneg E)
      StrictMono (fun _ z z' => StrictMono z ∧ StrictMono z') (Mixed.embedConfig B) 0 x y p
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (poissonWeight_nonneg _ _),
    ENNReal.toReal_ofReal (hn _), killed, measureReal_def] using h

/-- The independently killed law is the finite killed-generator exponential. -/
theorem killed_eq_exp (E : Environment) (N B : ℕ) (t : ℝ≥0) (x y : Chamber N B) :
    killed E t (natConfig x) (natConfig y) =
      NormedSpace.exp ((t : ℝ) • chamberGenerator E N B) x y := by
  have h := killed_hasSum E B t (natConfig x) (natConfig y) (fun i => (y.val i).isLt)
  simp only [boundedSkeleton_pow] at h
  exact h.unique (FiniteSemigroup.poisson_hasSum (chamberStep E N B) (jointClock E N) t x y)

theorem killed_eq_det_finite (E : Environment) (N B : ℕ) (t : ℝ≥0) (x y : Chamber N B) :
    killed E t (natConfig x) (natConfig y) =
      (Matrix.of fun i j => kernel E t (natConfig x i) (natConfig y j)).det := by
  rw [killed_eq_exp, ← liftGenerator_eq_chamber, ← MinorSemigroup.compound_exp]
  unfold MinorSemigroup.compound
  congr 1
  ext i j
  change NormedSpace.exp ((t : ℝ) • generatorMatrix E B) (x.val i) (y.val j) =
    kernel E t (x.val i).val (y.val j).val
  simpa only [flow_eq_exp_generator] using (kernel_eq_flow E B t (x.val i) (y.val j)).symm

/-- The killed determinant identity on the full, unbounded state space. -/
theorem killed_eq_det (E : Environment) {N : ℕ} (t : ℝ≥0) (x y : Config N)
    (hx : StrictMono x) (hy : StrictMono y) :
    killed E t x y = (Matrix.of fun i j => kernel E t (x i) (y j)).det := by
  let B := (∑ i, (x i + y i)) + 1
  have hb (i : Fin N) : x i < B ∧ y i < B := by
    have h := Finset.single_le_sum (fun j _ => Nat.zero_le (x j + y j)) (Finset.mem_univ i)
    dsimp [B]
    omega
  let a : Chamber N B := ⟨fun i => ⟨x i, (hb i).1⟩, fun _ _ hij => hx hij⟩
  let b : Chamber N B := ⟨fun i => ⟨y i, (hb i).2⟩, fun _ _ hij => hy hij⟩
  exact killed_eq_det_finite E N B t a b

noncomputable def transition (E : Environment) (r s : ℝ≥0) (x y : ℕ) : ℝ :=
  if r ≤ s then kernel E (s - r) x y else 0

noncomputable def killedTransition (E : Environment) {N : ℕ} (r s : ℝ≥0) (x y : Config N) : ℝ :=
  if r ≤ s then killed E (s - r) x y else 0

/-- Lemma 3.8, equation (230), in the continuous-time regime, for arbitrary
particle number, ordered endpoints, and absolute times r ≤ s. -/
theorem lemma_3_8 (E : Environment) {N : ℕ} (r s : ℝ≥0) (hrs : r ≤ s)
    (x y : Config N) (hx : StrictMono x) (hy : StrictMono y) :
    killedTransition E r s x y =
      (Matrix.of fun i j => transition E r s (x i) (y j)).det := by
  simp only [killedTransition, transition, ite_eq_left hrs]
  exact killed_eq_det E (s - r) x y hx hy

/-- Equation (230) with the left-hand side displayed as an actual probability. -/
theorem lemma_3_8_probability (E : Environment) {N : ℕ} (r s : ℝ≥0) (hrs : r ≤ s)
    (x y : Config N) (hx : StrictMono x) (hy : StrictMono y) :
    (killedLaw E (s - r) x y).real {true} =
      (Matrix.of fun i j => transition E r s (x i) (y j)).det := by
  simpa only [killedTransition, ite_eq_left hrs, killed] using lemma_3_8 E r s hrs x y hx hy

@[simp] theorem killed_zero (E : Environment) {N : ℕ} (x y : Config N)
    (hx : StrictMono x) (hy : StrictMono y) :
    killed E 0 x y = if x = y then 1 else 0 := by
  rw [killed_eq_det E 0 x y hx hy]
  simp only [kernel_zero]
  exact Bernoulli.det_delta x y hx hy

end PureBirth
