module

public import Bernoulli.GeometricNoncollision

/-! Common Bernoulli/geometric one-step environment, with absolute time indices. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace Mixed

structure Environment extends Bernoulli.Environment where
  beta : ℕ → ℝ
  geometric : ℕ → Bool
  beta_nonneg : ∀ t, 0 ≤ beta t
  bounded_rates : ∃ M : ℝ, ∀ x, rate x ≤ M

def Environment.toGeometric (E : Environment) : Geometric.Environment where
  rate := E.rate
  beta := E.beta
  rate_pos := E.rate_pos
  beta_nonneg := E.beta_nonneg

abbrev Config (N : ℕ) := Fin N → ℕ

/-- Definition 1.2, with the choice of update made at its absolute time. -/
noncomputable def step (E : Environment) (t x y : ℕ) : ℝ :=
  if E.geometric t then Geometric.step E.toGeometric t x y
  else Bernoulli.step E.toEnvironment t x y

theorem bernoulli_step_support (E : Bernoulli.Environment) (t x y : ℕ)
    (h : Bernoulli.step E t x y ≠ 0) : x ≤ y ∧ y ≤ x + 1 := by
  by_cases h₀ : y = x
  · omega
  · by_cases h₁ : y = x + 1
    · omega
    · simp [Bernoulli.step, h₀, h₁] at h

/-- The one-step Bernoulli determinant for ordered endpoints. -/
theorem bernoulli_det_step (E : Bernoulli.Environment) {N : ℕ} (t : ℕ)
    (x y : Config N) (hx : StrictMono x) (hy : StrictMono y) :
    (Matrix.of fun i j => Bernoulli.step E t (x i) (y j)).det =
      ∏ i, Bernoulli.step E t (x i) (y i) := by
  rw [Matrix.det_apply', Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have hp : (∏ i, Bernoulli.step E t (x (σ i)) (y i)) = 0 := by
      by_contra hp
      have hs (i : Fin N) := bernoulli_step_support E t (x (σ i)) (y i)
        ((Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i))
      have hm : StrictMono σ := by
        intro i j hij
        by_contra hn
        have hne : σ j ≠ σ i := σ.injective.ne (ne_of_lt hij).symm
        have hrev : σ j < σ i := lt_of_le_of_ne (le_of_not_gt hn) hne
        have hx' := hx hrev
        have hy' := hy hij
        have hi := hs i
        have hj := hs j
        omega
      exact hσ (Equiv.ext (fun i => congrFun hm.eq_id i))
    simp only [Matrix.of_apply, hp, mul_zero]
  · simp

theorem step_nonneg (E : Environment) (t x y : ℕ) : 0 ≤ step E t x y := by
  unfold step
  split_ifs
  · exact Geometric.step_nonneg E.toGeometric t x y
  · unfold Bernoulli.step
    split_ifs
    · exact sub_nonneg.mpr (E.admissible x t)
    · exact mul_nonneg (E.rate_pos x).le (E.alpha_nonneg t)
    · exact le_refl 0

theorem step_eq_zero_of_lt (E : Environment) (t x y : ℕ) (h : y < x) :
    step E t x y = 0 := by
  unfold step
  split_ifs
  · exact Geometric.step_eq_zero_of_lt E.toGeometric t x y h
  · by_contra hn
    exact (not_le_of_gt h) (bernoulli_step_support E.toEnvironment t x y hn).1

/-- Equations (5) and (6): Bernoulli endpoints stay strictly ordered;
geometric staircase paths must interlace. The starting configuration is ordered. -/
def SurvivesStep (E : Environment) {N : ℕ} (t : ℕ) (x y : Config N) : Prop :=
  StrictMono x ∧ if E.geometric t then Geometric.Interlaces x y else StrictMono y

noncomputable def independentStep (E : Environment) {N : ℕ} (t : ℕ)
    (x y : Config N) : ℝ := ∏ i, step E t (x i) (y i)

/-- Independently killed one-step weight, without a determinant. -/
noncomputable def killedStep (E : Environment) {N : ℕ} (t : ℕ)
    (x y : Config N) : ℝ := if SurvivesStep E t x y then independentStep E t x y else 0

theorem survivesStep_strictMono (E : Environment) {N : ℕ} (t : ℕ) (x y : Config N)
    (h : SurvivesStep E t x y) : StrictMono x ∧ StrictMono y := by
  refine ⟨h.1, ?_⟩
  have hs := h.2
  split_ifs at hs
  · exact Geometric.interlaces_strictMono x y hs
  · exact hs

theorem one_step_karlin_mcgregor (E : Environment) {N : ℕ} (t : ℕ)
    (x y : Config N) (hx : StrictMono x) (hy : StrictMono y) :
    killedStep E t x y = (Matrix.of fun i j => step E t (x i) (y j)).det := by
  cases h : E.geometric t with
  | false =>
    simpa [killedStep, independentStep, SurvivesStep, step, h, hx, hy] using
      (bernoulli_det_step E.toEnvironment t x y hx hy).symm
  | true =>
    simpa [killedStep, independentStep, SurvivesStep, step, h, hx,
      Geometric.killedStep, Geometric.independentStep] using
      Geometric.one_step_karlin_mcgregor E.toGeometric t x y hx hy

/-- Both choices of update are stochastic. Spatial boundedness is needed only
for the geometric normalization, not for finite endpoint truncation. -/
theorem step_hasSum (E : Environment) (r x : ℕ) : HasSum (fun y => step E r x y) 1 := by
  cases h : E.geometric r with
  | true =>
    obtain ⟨M, hM⟩ := E.bounded_rates
    simpa only [step, h, Bool.coe_true, ite_true] using
      Geometric.step_hasSum E.toGeometric r x M hM
  | false =>
    have hs := (hasSum_ite_eq x (1 - E.rate x * E.alpha r)).add
      (hasSum_ite_eq (x + 1) (E.rate x * E.alpha r))
    have hterm : ∀ y, step E r x y =
        (if y = x then 1 - E.rate x * E.alpha r else 0) +
        (if y = x + 1 then E.rate x * E.alpha r else 0) := by
      intro y
      by_cases hy : y = x
      · subst y
        simp [step, h, Bernoulli.step]
      · simp [step, h, Bernoulli.step, hy]
    simpa only [← hterm, sub_add_cancel] using hs

theorem step_total (E : Environment) (r x : ℕ) : ∑' y, step E r x y = 1 :=
  (step_hasSum E r x).tsum_eq

end Mixed
