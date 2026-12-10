module

public import Bernoulli.GeometricProbability
public import Bernoulli.Noncollision
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
The geometric one-step Karlin--McGregor identity for arXiv:2606.27261v1.
The killed weight is defined independently, from independent particle weights
and the staircase/interlacing survival rule in equation (6).
-/
@[expose] public section
set_option autoImplicit false

namespace Geometric

abbrev Config (N : ℕ) := Fin N → ℕ

/-- The relation `x₁ ≤ y₁ < x₂ ≤ y₂ < ... < xₙ ≤ yₙ`.
The cross inequalities are written for all ordered pairs of coordinates. -/
def Interlaces {N : ℕ} (x y : Config N) : Prop :=
  (∀ i, x i ≤ y i) ∧ ∀ i j, i < j → y i < x j

instance interlacesDecidable {N : ℕ} (x y : Config N) : Decidable (Interlaces x y) := by
  unfold Interlaces
  infer_instance

/-- The endpoint weight of independent one-step particle paths. -/
noncomputable def independentStep (E : Environment) {N : ℕ} (t : ℕ)
    (x y : Config N) : ℝ := ∏ i, step E t (x i) (y i)

/-- The killed one-step weight: the staircase paths must remain disjoint.
For fixed endpoints each particle has exactly one staircase path. -/
noncomputable def killedStep (E : Environment) {N : ℕ} (t : ℕ)
    (x y : Config N) : ℝ := by
  classical
  exact if Interlaces x y then independentStep E t x y else 0

theorem interlaces_refl {N : ℕ} (x : Config N) (hx : StrictMono x) :
    Interlaces x x := ⟨fun _ => le_rfl, fun _ _ h => hx h⟩

theorem interlaces_strictMono {N : ℕ} (x y : Config N) (h : Interlaces x y) :
    StrictMono y := fun _ _ hij => (h.2 _ _ hij).trans_le (h.1 _)


/-- Survival of the embedded staircase paths: jumps are nonnegative and the
closed vertical jump intervals of different particles are disjoint. -/
def StaircaseSurvives {N : ℕ} (x y : Config N) : Prop :=
  (∀ i, x i ≤ y i) ∧ ∀ i j, i < j →
    Disjoint (Set.Icc (x i) (y i)) (Set.Icc (x j) (y j))

/-- Under ordered starts, disjoint staircase intervals are exactly the
interlacing rule used for geometric collision times in equation (6). -/
theorem staircase_survives_iff_interlaces {N : ℕ} (x y : Config N) (hx : StrictMono x) :
    StaircaseSurvives x y ↔ Interlaces x y := by
  constructor
  · rintro ⟨hdiag, hdisj⟩
    refine ⟨hdiag, ?_⟩
    intro i j hij
    by_contra h
    have hmem : x j ∈ Set.Icc (x i) (y i) := ⟨(hx hij).le, le_of_not_gt h⟩
    have hmem' : x j ∈ Set.Icc (x j) (y j) := ⟨le_rfl, hdiag j⟩
    exact Set.disjoint_left.mp (hdisj i j hij) hmem hmem'
  · intro h
    refine ⟨h.1, ?_⟩
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact (not_le_of_gt (h.2 i j hij)) (hzj.1.trans hzi.2)

/-- The horizontal pieces after disjoint vertical jumps are also disjoint,
since the resulting endpoint configuration is strictly ordered. -/
theorem staircase_survives_strictMono {N : ℕ} (x y : Config N) (hx : StrictMono x)
    (h : StaircaseSurvives x y) : StrictMono y :=
  interlaces_strictMono x y ((staircase_survives_iff_interlaces x y hx).mp h)

/-- For ordered starts the all-pairs formulation is exactly the paper's
adjacent-coordinate formulation of interlacing. -/
theorem interlaces_iff_adjacent {n : ℕ} (x y : Config (n + 1)) (hx : StrictMono x) :
    Interlaces x y ↔ (∀ i, x i ≤ y i) ∧
      ∀ i : Fin n, y i.castSucc < x i.succ := by
  constructor
  · intro h
    exact ⟨h.1, fun i => h.2 i.castSucc i.succ Fin.castSucc_lt_succ⟩
  · rintro ⟨hdiag, hcross⟩
    refine ⟨hdiag, ?_⟩
    intro i j hij
    have hi : i.val < n := by have := j.isLt; omega
    let k : Fin n := ⟨i.val, hi⟩
    have hik : k.castSucc = i := Fin.ext rfl
    have hkj : k.succ ≤ j := by change k.val + 1 ≤ j.val; exact hij
    exact (hik ▸ hcross k).trans_le (hx.monotone hkj)

theorem independentStep_nonneg (E : Environment) {N : ℕ} (t : ℕ) (x y : Config N) :
    0 ≤ independentStep E t x y :=
  Finset.prod_nonneg (fun _ _ => step_nonneg E t _ _)

theorem killedStep_nonneg (E : Environment) {N : ℕ} (t : ℕ) (x y : Config N) :
    0 ≤ killedStep E t x y := by
  classical
  unfold killedStep
  split_ifs
  · exact independentStep_nonneg E t x y
  · exact le_refl 0

/-- If nonzero entries in increasing columns must have increasing row indices,
only the identity permutation can contribute to the determinant. -/
theorem det_eq_prod_of_ordered_support {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hsupport : ∀ i j k l, j < l → A i j ≠ 0 → A k l ≠ 0 → i < k) :
    A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply', Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have hp : (∏ i, A (σ i) i) = 0 := by
      by_contra hp
      have hnz : ∀ i, A (σ i) i ≠ 0 :=
        fun i => (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
      have hm : StrictMono σ := fun i j hij => hsupport _ _ _ _ hij (hnz i) (hnz j)
      exact hσ (Equiv.ext (fun i => congrFun hm.eq_id i))
    rw [hp, mul_zero]
  · simp

/-- The unweighted upward-path incidence matrix. -/
noncomputable def indicatorMatrix {N : ℕ} (x y : Config N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if x i ≤ y j then 1 else 0

/-- Successive column differences of the incidence matrix. -/
noncomputable def intervalMatrix {n : ℕ} (x y : Config (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.cases (if x i ≤ y 0 then 1 else 0)
    (fun k => if y k.castSucc < x i ∧ x i ≤ y k.succ then 1 else 0) j

theorem intervalMatrix_values {n : ℕ} (x y : Config (n + 1)) (i j : Fin (n + 1)) :
    intervalMatrix x y i j = 0 ∨ intervalMatrix x y i j = 1 := by
  refine Fin.cases ?_ (fun k => ?_) j <;> simp only [intervalMatrix, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ] <;> split_ifs <;> simp

theorem intervalMatrix_support {n : ℕ} (x y : Config (n + 1)) (hy : StrictMono y)
    (i j : Fin (n + 1)) :
    intervalMatrix x y i j ≠ 0 ↔ x i ≤ y j ∧ ∀ k, k < j → y k < x i := by
  refine Fin.cases ?_ (fun j => ?_) j
  · by_cases h : x i ≤ y 0 <;> simp [intervalMatrix, h]
  · simp only [intervalMatrix, Matrix.of_apply, Fin.cases_succ]
    constructor
    · intro h
      have hp : y j.castSucc < x i ∧ x i ≤ y j.succ := by
        by_contra hn
        simp [hn] at h
      refine ⟨hp.2, ?_⟩
      intro k hk
      have hkj : k ≤ j.castSucc := by change k.val ≤ j.val; exact Nat.le_of_lt_succ hk
      exact (hy.monotone hkj).trans_lt hp.1
    · intro h
      have hp : y j.castSucc < x i ∧ x i ≤ y j.succ :=
        ⟨h.2 j.castSucc Fin.castSucc_lt_succ, h.1⟩
      simp [hp]

theorem det_indicator_eq_det_interval {n : ℕ} (x y : Config (n + 1))
    (hy : StrictMono y) : (indicatorMatrix x y).det = (intervalMatrix x y).det := by
  apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => (1 : ℝ))
  · intro i
    rfl
  · intro i j
    have hj : y j.castSucc < y j.succ := hy Fin.castSucc_lt_succ
    simp only [indicatorMatrix, intervalMatrix, Matrix.of_apply, Fin.cases_succ, one_mul]
    by_cases hprev : x i ≤ y j.castSucc
    · have hnext : x i ≤ y j.succ := hprev.trans hj.le
      have hnot : ¬ y j.castSucc < x i := not_lt.mpr hprev
      simp [hprev, hnext, hnot]
    · have hlt : y j.castSucc < x i := lt_of_not_ge hprev
      by_cases hnext : x i ≤ y j.succ <;> simp [hprev, hnext, hlt]

/-- The incidence determinant detects precisely the staircase interlacing rule. -/
theorem det_indicator {N : ℕ} (x y : Config N) (hx : StrictMono x) (hy : StrictMono y) :
    (indicatorMatrix x y).det = if Interlaces x y then 1 else 0 := by
  classical
  cases N with
  | zero => simp [indicatorMatrix, Interlaces]
  | succ n =>
    rw [det_indicator_eq_det_interval x y hy]
    rw [det_eq_prod_of_ordered_support (intervalMatrix x y) ?_]
    · by_cases h : Interlaces x y
      · rw [ite_eq_left h]
        apply Finset.prod_eq_one
        intro i _
        have hnz : intervalMatrix x y i i ≠ 0 :=
          (intervalMatrix_support x y hy i i).mpr ⟨h.1 i, fun j hj => h.2 j i hj⟩
        exact (intervalMatrix_values x y i i).resolve_left (fun h => hnz h)
      · rw [ite_eq_right h]
        by_cases hall : ∀ i, intervalMatrix x y i i ≠ 0
        · apply (h ?_).elim
          exact ⟨fun i => ((intervalMatrix_support x y hy i i).mp (hall i)).1,
            fun i j hij => ((intervalMatrix_support x y hy j j).mp (hall j)).2 i hij⟩
        · obtain ⟨i, hi⟩ := not_forall.mp hall
          exact Finset.prod_eq_zero (Finset.mem_univ i) (not_not.mp hi)
    · intro i j k l hjl hij hkl
      have hi := (intervalMatrix_support x y hy i j).mp hij
      have hk := (intervalMatrix_support x y hy k l).mp hkl
      exact hx.lt_iff_lt.mp (hi.1.trans_lt (hk.2 j hjl))

/-- Products over consecutive jump intervals compose exactly. -/
theorem tail_add (E : Environment) (t y n k : ℕ) :
    tail E t y (n + k) = tail E t y n * tail E t (y + n) k := by
  simpa only [tail, Nat.add_assoc] using
    Finset.prod_range_add (fun i => jumpFactor E t (y + i)) n k

/-- A cumulative product used to factor the one-step kernel. -/
noncomputable def passProduct (E : Environment) (t x : ℕ) : ℝ := tail E t 0 x

theorem passProduct_add (E : Environment) (t y k : ℕ) :
    passProduct E t (y + k) = passProduct E t y * tail E t y k := by
  simpa only [passProduct, Nat.zero_add] using tail_add E t 0 y k

theorem passProduct_pos (E : Environment) (t x : ℕ) (hbeta : 0 < E.beta t) :
    0 < passProduct E t x := by
  unfold passProduct tail
  apply Finset.prod_pos
  intro i _
  exact div_pos (mul_pos hbeta (E.rate_pos _)) (denominator_pos E t _)

theorem passProduct_mul_step (E : Environment) (t x z : ℕ) (hxz : x ≤ z) :
    passProduct E t x * step E t x z = passProduct E t z / (1 + E.beta t * E.rate z) := by
  have hend : x + (z - x) = z := Nat.add_sub_of_le hxz
  have hp : passProduct E t z = passProduct E t x * tail E t x (z - x) := by
    simpa only [hend] using passProduct_add E t x (z - x)
  rw [step, ite_eq_left hxz, jumpWeight, hend]
  calc
    _ = (passProduct E t x * tail E t x (z - x)) /
        (1 + E.beta t * E.rate z) := by ring
    _ = _ := by rw [← hp]

/-- For positive beta, the geometric transition separates into a row factor,
a column factor, and the upward-path incidence matrix. -/
theorem step_factorization (E : Environment) (t x z : ℕ) (hbeta : 0 < E.beta t) :
    step E t x z = (passProduct E t x)⁻¹ *
      (passProduct E t z / (1 + E.beta t * E.rate z)) * (if x ≤ z then 1 else 0) := by
  by_cases hxz : x ≤ z
  · rw [ite_eq_left hxz, mul_one]
    calc
      _ = (passProduct E t x)⁻¹ * (passProduct E t x * step E t x z) := by
        rw [← mul_assoc, inv_mul_cancel₀ (passProduct_pos E t x hbeta).ne', one_mul]
      _ = _ := by rw [passProduct_mul_step E t x z hxz]
  · simp [step, hxz]

/-- The determinant identity for positive geometric temporal parameter. -/
theorem det_step_pos (E : Environment) {N : ℕ} (t : ℕ) (x y : Config N)
    (hx : StrictMono x) (hy : StrictMono y) (hbeta : 0 < E.beta t) :
    Matrix.det (Matrix.of fun i j => step E t (x i) (y j)) = killedStep E t x y := by
  classical
  let a : Fin N → ℝ := fun i => (passProduct E t (x i))⁻¹
  let b : Fin N → ℝ := fun j => passProduct E t (y j) / (1 + E.beta t * E.rate (y j))
  have hm : (Matrix.of fun i j => step E t (x i) (y j)) =
      Matrix.of (fun i j => a i * (b j * indicatorMatrix x y i j)) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [step_factorization E t (x i) (y j) hbeta]
    simp only [a, b, indicatorMatrix, Matrix.of_apply]
    ring
  have hrow : (Matrix.of fun i j => a i * (b j * indicatorMatrix x y i j)).det =
      (∏ i, a i) * (Matrix.of fun i j => b j * indicatorMatrix x y i j).det := by
    simpa only [Matrix.of_apply] using
      Matrix.det_mul_column a (Matrix.of fun i j => b j * indicatorMatrix x y i j)
  have hcol : (Matrix.of fun i j => b j * indicatorMatrix x y i j).det =
      (∏ j, b j) * (indicatorMatrix x y).det :=
    Matrix.det_mul_row b (indicatorMatrix x y)
  rw [hm, hrow, hcol, det_indicator x y hx hy]
  unfold killedStep
  by_cases h : Interlaces x y
  · simp only [ite_eq_left h, mul_one]
    have hdiag : ∀ i, step E t (x i) (y i) = a i * b i := by
      intro i
      rw [step_factorization E t (x i) (y i) hbeta, ite_eq_left (h.1 i), mul_one]
    simp only [independentStep, hdiag, Finset.prod_mul_distrib]
  · simp [h]

/-- A zero geometric parameter makes the single-particle update deterministic. -/
theorem step_beta_zero (E : Environment) (t x z : ℕ) (hbeta : E.beta t = 0) :
    step E t x z = if x = z then 1 else 0 := by
  rw [step]
  by_cases hxz : x = z
  · subst z
    simp [jumpWeight_beta_zero E t x _ hbeta]
  · by_cases hle : x ≤ z
    · have hne : z - x ≠ 0 := by omega
      simp [hle, jumpWeight_beta_zero E t x _ hbeta, hne, hxz]
    · simp [hle, hxz]

/-- A product of coordinate deltas is the delta of the full configuration. -/
theorem prod_delta {N : ℕ} (x y : Config N) :
    (∏ i, if x i = y i then (1 : ℝ) else 0) = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! heq
      exact h (funext heq)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The determinant identity includes the degenerate zero-parameter update. -/
theorem det_step_zero (E : Environment) {N : ℕ} (t : ℕ) (x y : Config N)
    (hx : StrictMono x) (hy : StrictMono y) (hbeta : E.beta t = 0) :
    Matrix.det (Matrix.of fun i j => step E t (x i) (y j)) = killedStep E t x y := by
  classical
  simp only [step_beta_zero E t _ _ hbeta]
  rw [Bernoulli.det_delta x y hx hy]
  simp only [killedStep, independentStep, step_beta_zero E t _ _ hbeta, prod_delta]
  by_cases h : x = y
  · subst y
    simp [interlaces_refl x hx]
  · simp [h]

/-- The geometric one-step case of Lemma 3.8, equation (230), for arbitrary N,
ordered configurations, and absolute time t. The killed side is defined from
independent weights and equation (6), without determinants. -/
theorem one_step_karlin_mcgregor (E : Environment) {N : ℕ} (t : ℕ) (x y : Config N)
    (hx : StrictMono x) (hy : StrictMono y) :
    killedStep E t x y = Matrix.det (Matrix.of fun i j => step E t (x i) (y j)) := by
  rcases (E.beta_nonneg t).eq_or_lt with hzero | hpos
  · exact (det_step_zero E t x y hx hy hzero.symm).symm
  · exact (det_step_pos E t x y hx hy hpos).symm

/-- The actual joint law of independent one-step particle updates. -/
noncomputable def independentLaw (E : Environment) {N : ℕ} (t : ℕ)
    (x : Config N) : MeasureTheory.Measure (Config N) :=
  MeasureTheory.Measure.pi (fun i => law E t (x i))

/-- The killed law is independently defined by restricting the product law
to the event of disjoint embedded staircase paths. -/
noncomputable def killedLaw (E : Environment) {N : ℕ} (t : ℕ)
    (x : Config N) : MeasureTheory.Measure (Config N) :=
  (independentLaw E t x).restrict {y | StaircaseSurvives x y}

theorem independentLaw_isProbabilityMeasure (E : Environment) {N : ℕ} (t : ℕ)
    (x : Config N) (M : ℝ) (hM : ∀ z, E.rate z ≤ M) :
    MeasureTheory.IsProbabilityMeasure (independentLaw E t x) := by
  let : ∀ i : Fin N, MeasureTheory.IsProbabilityMeasure (law E t (x i)) :=
    fun i => law_isProbabilityMeasure E t (x i) M hM
  unfold independentLaw
  infer_instance

/-- The independent product law has the expected product singleton masses. -/
theorem independentLaw_singleton (E : Environment) {N : ℕ} (t : ℕ)
    (x y : Config N) (M : ℝ) (hM : ∀ z, E.rate z ≤ M) :
    independentLaw E t x {y} = ENNReal.ofReal (independentStep E t x y) := by
  let : ∀ i : Fin N, MeasureTheory.IsProbabilityMeasure (law E t (x i)) :=
    fun i => law_isProbabilityMeasure E t (x i) M hM
  rw [independentLaw, MeasureTheory.Measure.pi_singleton]
  simp only [law_singleton, independentStep,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => step_nonneg E t _ _)]

/-- The algebraic killed weight is the singleton mass of the independently
constructed killed probability law. -/
theorem killedLaw_singleton (E : Environment) {N : ℕ} (t : ℕ)
    (x y : Config N) (hx : StrictMono x) (M : ℝ) (hM : ∀ z, E.rate z ≤ M) :
    killedLaw E t x {y} = ENNReal.ofReal (killedStep E t x y) := by
  classical
  rw [killedLaw, MeasureTheory.Measure.restrict_apply (measurableSet_singleton y)]
  by_cases h : Interlaces x y
  · have hs : y ∈ {z | StaircaseSurvives x z} :=
      (staircase_survives_iff_interlaces x y hx).mpr h
    rw [Set.singleton_inter_of_mem hs, independentLaw_singleton E t x y M hM]
    simp only [killedStep, ite_eq_left h]
  · have hs : y ∉ {z | StaircaseSurvives x z} := by
      intro hs
      exact h ((staircase_survives_iff_interlaces x y hx).mp hs)
    rw [Set.singleton_inter_of_notMem hs]
    simp [killedStep, h]

/-- The geometric one-step form of equation (230), for the genuinely killed
independent probability law. Spatial boundedness is used only to normalize the laws. -/
theorem one_step_killed_probability (E : Environment) {N : ℕ} (t : ℕ)
    (x y : Config N) (hx : StrictMono x) (hy : StrictMono y)
    (M : ℝ) (hM : ∀ z, E.rate z ≤ M) :
    killedLaw E t x {y} =
      ENNReal.ofReal (Matrix.det (Matrix.of fun i j => step E t (x i) (y j))) := by
  rw [killedLaw_singleton E t x y hx M hM, one_step_karlin_mcgregor E t x y hx hy]

/-- Killing removes mass from the independent probability law. -/
theorem killedLaw_total_le_one (E : Environment) {N : ℕ} (t : ℕ)
    (x : Config N) (M : ℝ) (hM : ∀ z, E.rate z ≤ M) :
    killedLaw E t x Set.univ ≤ 1 := by
  let := independentLaw_isProbabilityMeasure E t x M hM
  rw [killedLaw, MeasureTheory.Measure.restrict_apply_univ]
  exact MeasureTheory.prob_le_one

/-- Every ordered geometric transition minor is nonnegative. -/
theorem det_step_nonneg (E : Environment) {N : ℕ} (t : ℕ) (x y : Config N)
    (hx : StrictMono x) (hy : StrictMono y) :
    0 ≤ Matrix.det (Matrix.of fun i j => step E t (x i) (y j)) := by
  rw [← one_step_karlin_mcgregor E t x y hx hy]
  exact killedStep_nonneg E t x y

/-- Equation (230) for one geometric update, expressed as an ordinary real
probability. The start time is t and the end time is t+1. -/
theorem one_step_lemma_3_8 (E : Environment) {N : ℕ} (t : ℕ)
    (x y : Config N) (hx : StrictMono x) (hy : StrictMono y)
    (M : ℝ) (hM : ∀ z, E.rate z ≤ M) :
    (killedLaw E t x).real {y} =
      Matrix.det (Matrix.of fun i j => step E t (x i) (y j)) := by
  rw [MeasureTheory.measureReal_def, one_step_killed_probability E t x y hx hy M hM]
  exact ENNReal.toReal_ofReal (det_step_nonneg E t x y hx hy)

end Geometric
