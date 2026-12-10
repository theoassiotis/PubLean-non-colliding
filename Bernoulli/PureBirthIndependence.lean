module

public import Bernoulli.PureBirthKilled
public import Bernoulli.ProductSemigroup

/-! The unrestricted sequential Poisson histories have independent particle
transition laws, with the same single-particle kernel used in the determinant. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped NNReal Matrix.Norms.Operator

namespace PureBirth

theorem prod_delta {N : ℕ} (x y : Config N) : (∏ i, delta (x i) (y i)) = delta x y := by
  by_cases h : x = y
  · subst y
    simp [delta]
  · have hi : ∃ i, x i ≠ y i := by simpa only [funext_iff, not_forall] using h
    obtain ⟨i, hi⟩ := hi
    rw [show delta x y = 0 by simp [delta, h]]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [delta, hi])

theorem prod_delta_update {N : ℕ} (x y : Config N) (i : Fin N) (v : ℕ) :
    (∏ k ∈ Finset.univ.erase i, delta (x k) (y k)) * delta v (y i) =
      delta (Function.update x i v) y := by
  rw [← prod_delta]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · simp

noncomputable def fullStep (E : Environment) (N B : ℕ) :
    Matrix (Fin N → Fin B) (Fin N → Fin B) ℝ :=
  fun x y => scanStep E (Mixed.embedConfig B x) (Mixed.embedConfig B y)

theorem product_generator_eq_scan (E : Environment) (N B : ℕ) :
    ProductSemigroup.generator N (generatorMatrix E B) =
      (jointClock E N : ℝ) • (fullStep E N B - 1) := by
  ext x y
  let a : Config N := Mixed.embedConfig B x
  let b : Config N := Mixed.embedConfig B y
  have heq : a = b ↔ x = y :=
    ⟨fun h => Mixed.embedConfig_injective B h, fun h => congrArg (Mixed.embedConfig B) h⟩
  have hd : delta a b = if x = y then 1 else 0 := by simp only [delta, heq]
  have hp (i : Fin N) : (∏ k ∈ Finset.univ.erase i, if x k = y k then (1 : ℝ) else 0) =
      ∏ k ∈ Finset.univ.erase i, delta (a k) (b k) := by
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : x k = y k
    · simp [delta, a, b, Mixed.embedConfig, hk]
    · have hv : (x k).val ≠ (y k).val := fun h => hk (Fin.ext h)
      simp [delta, a, b, Mixed.embedConfig, hk, hv]
  simp only [ProductSemigroup.generator, generatorMatrix_delta, hp]
  have hterm (i : Fin N) :
      (∏ k ∈ Finset.univ.erase i, delta (a k) (b k)) *
        (E.rate (a i) * (delta (a i + 1) (b i) - delta (a i) (b i))) =
      E.rate (a i) * (delta (jump a i) b - delta a b) := by
    rw [mul_comm (E.rate (a i)), ← mul_assoc, mul_sub,
      prod_delta_update, prod_delta_update, Function.update_eq_self]
    change (delta (jump a i) b - delta a b) * E.rate (a i) = _
    ring
  change (∑ i, (∏ k ∈ Finset.univ.erase i, delta (a k) (b k)) *
    (E.rate (a i) * (delta (a i + 1) (b i) - delta (a i) (b i)))) = _
  simp only [hterm]
  rw [← scan_generator E a b, hd]
  rfl

noncomputable def boundedJoint (E : Environment) {N : ℕ} (B r n : ℕ) (x y : Config N) : ℝ :=
  WeightedPaths.total (fun _ => scanStep E) (fun _ => True) (fun _ _ _ => True)
    (Mixed.embedConfig B) r n x y

theorem joint_hasSum_bounded (E : Environment) {N : ℕ} (B r n : ℕ)
    (x y : Config N) (hy : ∀ i, y i < B) :
    HasSum (fun p : Bernoulli.History (Config N) n => WeightedPaths.term (fun _ => scanStep E)
      (fun _ => True) (fun _ _ _ => True) id r x y p) (boundedJoint E B r n x y) := by
  apply WeightedPaths.full_hasSum_total _ _ _ (fun _ => scanStep_mono E) _
    (Mixed.embedConfig_injective B)
  intro z hzy
  exact ⟨fun i => ⟨z i, (hzy i).trans_lt (hy i)⟩, rfl⟩

theorem boundedJoint_pow (E : Environment) (N B r n : ℕ) (x y : Fin N → Fin B) :
    boundedJoint E B r n (Mixed.embedConfig B x) (Mixed.embedConfig B y) =
      (fullStep E N B ^ n) x y := by
  induction n generalizing r x with
  | zero =>
    have he : Mixed.embedConfig B x = Mixed.embedConfig B y ↔ x = y :=
      ⟨fun h => Mixed.embedConfig_injective B h, fun h => congrArg (Mixed.embedConfig B) h⟩
    simp [boundedJoint, Matrix.one_apply, he]
  | succ n ih =>
    simp only [boundedJoint, WeightedPaths.total_succ, ite_true] at *
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih]
    rfl

/-- Summing the unrestricted history weights gives a product of exactly the
same single-particle transition probabilities as in Lemma 3.8. -/
theorem joint_poisson_hasSum (E : Environment) (N B : ℕ) (t : ℝ≥0) (x y : Fin N → Fin B) :
    HasSum (fun n => poissonWeight (jointClock E N * t) n *
      boundedJoint E B 0 n (Mixed.embedConfig B x) (Mixed.embedConfig B y))
      (∏ i, kernel E t (x i).val (y i).val) := by
  have h := FiniteSemigroup.poisson_hasSum (fullStep E N B) (jointClock E N) t x y
  rw [← product_generator_eq_scan, ← ProductSemigroup.product_exp] at h
  convert! h using 1
  · ext n
    rw [boundedJoint_pow]
  · change _ = ∏ i, NormedSpace.exp ((t : ℝ) • generatorMatrix E B) (x i) (y i)
    apply Finset.prod_congr rfl
    intro i _
    simpa only [flow_eq_exp_generator] using kernel_eq_flow E B t (x i) (y i)

noncomputable def jointEndpointLaw (E : Environment) {N : ℕ} (n : ℕ) (x : Config N) : PMF (Config N) :=
  (jointPathLaw E n x).map (WeightedPaths.endpoint id x)

theorem jointEndpointLaw_apply (E : Environment) {N : ℕ} (B n : ℕ) (x y : Config N)
    (hy : ∀ i, y i < B) :
    jointEndpointLaw E n x y = ENNReal.ofReal (boundedJoint E B 0 n x y) := by
  rw [jointEndpointLaw, PMF.map_apply]
  calc
    _ = ∑' p : Bernoulli.History (Config N) n, ENNReal.ofReal (WeightedPaths.term (fun _ => scanStep E)
        (fun _ => True) (fun _ _ _ => True) id 0 x y p) := by
      apply tsum_congr
      intro p
      by_cases hp : WeightedPaths.endpoint id x p = y
      · simp [WeightedPaths.term, hp, WeightedPaths.survives_true 0 x p, jointPathLaw, WeightedPaths.pathLaw]
        rfl
      · simp [WeightedPaths.term, hp, Ne.symm hp]
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg
      (fun p => WeightedPaths.term_nonneg (fun _ => scanStep E) (fun _ => scanStep_nonneg E)
        (fun _ => True) (fun _ _ _ => True) id 0 x y p)
      (joint_hasSum_bounded E B 0 n x y hy).summable).symm.trans
        (congrArg ENNReal.ofReal (joint_hasSum_bounded E B 0 n x y hy).tsum_eq)

noncomputable def jointLaw (E : Environment) {N : ℕ} (t : ℝ≥0) (x : Config N) : Measure (Config N) :=
  Measure.sum fun n => ENNReal.ofReal (poissonWeight (jointClock E N * t) n) •
    (jointEndpointLaw E n x).toMeasure

instance jointLaw_isProbabilityMeasure (E : Environment) {N : ℕ} (t : ℝ≥0) (x : Config N) :
    IsProbabilityMeasure (jointLaw E t x) := by
  constructor
  rw [jointLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (poissonWeight_nonneg _)
    (poissonWeight_hasSum _).summable, (poissonWeight_hasSum _).tsum_eq, ENNReal.ofReal_one]

/-- Independence of the normalized joint endpoint distribution. -/
theorem jointLaw_singleton (E : Environment) (N B : ℕ) (t : ℝ≥0) (x y : Fin N → Fin B) :
    jointLaw E t (Mixed.embedConfig B x) {Mixed.embedConfig B y} =
      ENNReal.ofReal (∏ i, kernel E t (x i).val (y i).val) := by
  rw [jointLaw, Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [smul_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    jointEndpointLaw_apply E B _ (Mixed.embedConfig B x) (Mixed.embedConfig B y)
      (fun i => (y i).isLt), smul_eq_mul]
  simp only [← ENNReal.ofReal_mul (poissonWeight_nonneg _ _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg]
  · exact congrArg ENNReal.ofReal (joint_poisson_hasSum E N B t x y).tsum_eq
  · intro n
    apply mul_nonneg (poissonWeight_nonneg _ _)
    apply Finset.sum_nonneg
    intro p _
    exact WeightedPaths.term_nonneg (fun _ => scanStep E) (fun _ => scanStep_nonneg E)
      (fun _ => True) (fun _ _ _ => True) (Mixed.embedConfig B) 0 _ _ p
  · exact (joint_poisson_hasSum E N B t x y).summable

theorem jointLaw_singleton_full (E : Environment) {N : ℕ} (t : ℝ≥0) (x y : Config N) :
    jointLaw E t x {y} = ENNReal.ofReal (∏ i, kernel E t (x i) (y i)) := by
  let B := (∑ i, (x i + y i)) + 1
  have hb (i : Fin N) : x i < B ∧ y i < B := by
    have h := Finset.single_le_sum (fun j _ => Nat.zero_le (x j + y j)) (Finset.mem_univ i)
    dsimp [B]
    omega
  let a : Fin N → Fin B := fun i => ⟨x i, (hb i).1⟩
  let b : Fin N → Fin B := fun i => ⟨y i, (hb i).2⟩
  exact jointLaw_singleton E N B t a b

theorem law_singleton_kernel (E : Environment) (t : ℝ≥0) (x y : ℕ) :
    law E t x {y} = ENNReal.ofReal (kernel E t x y) :=
  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- The entire normalized joint transition measure is the independent product
of the already verified single-particle probability measures. -/
theorem jointLaw_eq_pi (E : Environment) {N : ℕ} (t : ℝ≥0) (x : Config N) :
    jointLaw E t x = Measure.pi (fun i => law E t (x i)) := by
  apply Measure.ext_of_singleton
  intro y
  rw [jointLaw_singleton_full, Measure.pi_singleton]
  simp only [law_singleton_kernel]
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => measureReal_nonneg)

theorem jointLaw_real_singleton (E : Environment) {N : ℕ} (t : ℝ≥0) (x y : Config N) :
    (jointLaw E t x).real {y} = ∏ i, kernel E t (x i) (y i) := by
  rw [measureReal_def, jointLaw_singleton_full, ENNReal.toReal_ofReal]
  exact Finset.prod_nonneg (fun _ _ => measureReal_nonneg)

/-- Independence extends to every finite cylinder of Markov transition weights,
not just to a single endpoint distribution. Durations may vary at every step. -/
theorem joint_cylinder_factorization (E : Environment) (N n : ℕ)
    (duration : Fin n → ℝ≥0) (states : Fin (n + 1) → Config N) :
    (∏ k : Fin n, (jointLaw E (duration k) (states k.castSucc)).real {states k.succ}) =
      ∏ i : Fin N, ∏ k : Fin n, kernel E (duration k) (states k.castSucc i) (states k.succ i) := by
  simp only [jointLaw_real_singleton]
  exact Finset.prod_comm

end PureBirth
