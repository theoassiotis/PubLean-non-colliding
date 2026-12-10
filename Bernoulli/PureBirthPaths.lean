module

public import Bernoulli.PureBirthSemigroup

/-! Poissonized sequential particle histories. The killed transition is defined
by chamber survival, independently of all determinant expressions. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped NNReal

namespace PureBirth

abbrev Config (N : ℕ) := Fin N → ℕ

def jump {N : ℕ} (x : Config N) (i : Fin N) : Config N :=
  Function.update x i (x i + 1)

noncomputable def delta {S : Type} (x y : S) : ℝ := if x = y then 1 else 0

/-- One idle channel and one Bernoulli channel per particle. The idle channel
allows the same definition to cover zero particles. -/
noncomputable def scanStep (E : Environment) {N : ℕ} (x y : Config N) : ℝ :=
  (delta x y + ∑ i, ((1 - E.rate (x i) * E.ceiling⁻¹) * delta x y +
    (E.rate (x i) * E.ceiling⁻¹) * delta (jump x i) y)) / (N + 1 : ℕ)

noncomputable def jointClock (E : Environment) (N : ℕ) : ℝ≥0 :=
  (N + 1 : ℕ) * clockRate E

theorem scanStep_nonneg (E : Environment) {N : ℕ} (x y : Config N) :
    0 ≤ scanStep E x y := by
  have hd {S : Type} (x y : S) : 0 ≤ delta x y := by unfold delta; split_ifs <;> norm_num
  unfold scanStep
  apply div_nonneg
  · apply add_nonneg (hd x y)
    apply Finset.sum_nonneg
    intro i _
    have hp : E.rate (x i) * E.ceiling⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ E.ceiling_pos).mpr (by simpa using E.rate_le (x i))
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp) (hd x y))
      (mul_nonneg (mul_nonneg (E.rate_pos (x i)).le (inv_nonneg.mpr E.ceiling_pos.le))
        (hd (jump x i) y))
  · positivity

theorem scanStep_hasSum (E : Environment) {N : ℕ} (x : Config N) :
    HasSum (scanStep E x) 1 := by
  have hd (x : Config N) : HasSum (delta x) 1 := by
    have he : delta x = fun y => if y = x then (1 : ℝ) else 0 := by
      funext y
      simp [delta, eq_comm]
    rw [he]
    exact hasSum_ite_eq x (1 : ℝ)
  have hi (i : Fin N) := ((hd x).mul_left (1 - E.rate (x i) * E.ceiling⁻¹)).add
    ((hd (jump x i)).mul_left (E.rate (x i) * E.ceiling⁻¹))
  have h := ((hd x).add (hasSum_sum (s := Finset.univ) (fun i _ => hi i))).div_const (N + 1 : ℕ)
  change HasSum (fun y => scanStep E x y) 1
  convert h using 1
  · rfl
  · have hn : (N : ℝ) + 1 ≠ 0 := by positivity
    simp [add_comm, hn]

theorem scanStep_total_ennreal (E : Environment) {N : ℕ} (x : Config N) :
    (∑' y, ENNReal.ofReal (scanStep E x y)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (scanStep_nonneg E x) (scanStep_hasSum E x).summable,
    (scanStep_hasSum E x).tsum_eq, ENNReal.ofReal_one]

theorem scanStep_mono (E : Environment) {N : ℕ} (x y : Config N)
    (h : scanStep E x y ≠ 0) : x ≤ y := by
  have hj (i : Fin N) : x ≤ jump x i := by
    intro k
    by_cases hk : k = i <;> simp [jump, hk]
  by_cases he : x = y
  · exact he.le
  by_cases he' : ∃ i, jump x i = y
  · obtain ⟨i, rfl⟩ := he'
    exact hj i
  · push Not at he'
    exact (h (by simp [scanStep, delta, he, he'])).elim

/-- A finite history of configurations under the sequential independent generator. -/
noncomputable def jointPathLaw (E : Environment) {N : ℕ} (n : ℕ) (x : Config N) :
    PMF (Bernoulli.History (Config N) n) :=
  WeightedPaths.pathLaw (fun _ => scanStep E) (fun _ => scanStep_nonneg E)
    (fun _ => scanStep_total_ennreal E) 0 n x

/-- Every state, including the initial and terminal states, stays strictly ordered. -/
def Survives {N n : ℕ} (x : Config N) (p : Bernoulli.History (Config N) n) : Prop :=
  WeightedPaths.Survives StrictMono (fun _ z z' => StrictMono z ∧ StrictMono z') id 0 x p

noncomputable def killedEventLaw (E : Environment) {N : ℕ} (n : ℕ) (x y : Config N) : PMF Bool :=
  WeightedPaths.eventLaw (fun _ => scanStep E) (fun _ => scanStep_nonneg E)
    (fun _ => scanStep_total_ennreal E) StrictMono (fun _ z z' => StrictMono z ∧ StrictMono z') 0 n x y

theorem survives_iff_all_updates {N n : ℕ} (x : Config N)
    (p : Bernoulli.History (Config N) n) :
    Survives x p ↔ ∀ k, k ≤ n → StrictMono (WeightedPaths.stateAt id x p k) := by
  rw [Survives, WeightedPaths.survives_iff_updates]
  constructor
  · rintro ⟨he, hs⟩ k hk
    by_cases hkn : k = n
    · subst k
      simpa using he
    · exact (hs k (by omega)).1
  · intro hs
    exact ⟨by simpa using hs n le_rfl, fun k hk => ⟨hs k hk.le, hs (k + 1) (by omega)⟩⟩

/-- The Poissonized probability of the prescribed endpoint and chamber survival. -/
noncomputable def killedLaw (E : Environment) {N : ℕ} (t : ℝ≥0) (x y : Config N) : Measure Bool :=
  Measure.sum fun n => ENNReal.ofReal (poissonWeight (jointClock E N * t) n) •
    (killedEventLaw E n x y).toMeasure

instance killedLaw_isProbabilityMeasure (E : Environment) {N : ℕ} (t : ℝ≥0) (x y : Config N) :
    IsProbabilityMeasure (killedLaw E t x y) := by
  constructor
  rw [killedLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (poissonWeight_nonneg _)
    (poissonWeight_hasSum _).summable, (poissonWeight_hasSum _).tsum_eq, ENNReal.ofReal_one]

noncomputable def killed (E : Environment) {N : ℕ} (t : ℝ≥0) (x y : Config N) : ℝ :=
  (killedLaw E t x y).real {true}

end PureBirth
