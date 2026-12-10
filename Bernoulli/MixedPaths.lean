module

public import Bernoulli.MixedStep
public import Bernoulli.FinitePaths

/-! Mixed finite-horizon kernels as independent weighted path sums. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace Mixed

open Bernoulli (History)

/-- Embed a configuration in a finite spatial box into the full state space. -/
def embedConfig {N : ℕ} (B : ℕ) (z : Fin N → Fin B) : Config N := fun i => (z i).val

theorem embedConfig_injective {N : ℕ} (B : ℕ) :
    Function.Injective (@embedConfig N B) := by
  intro z w h
  funext i
  apply Fin.ext
  exact congrFun h i

theorem embedConfig_strictMono_iff {N B : ℕ} (z : Fin N → Fin B) :
    StrictMono (embedConfig B z) ↔ StrictMono z := Iff.rfl

theorem step_mono (E : Environment) (r x z : ℕ) (h : step E r x z ≠ 0) : x ≤ z := by
  by_contra hn
  exact h (step_eq_zero_of_lt E r x z (lt_of_not_ge hn))

theorem independentStep_mono (E : Environment) {N : ℕ} (r : ℕ) (x z : Config N)
    (h : independentStep E r x z ≠ 0) : x ≤ z := by
  intro i
  exact step_mono E r (x i) (z i) ((Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i))

/-- All single-particle paths, with their independent one-step weights. -/
noncomputable def kernel (E : Environment) (r n x y : ℕ) : ℝ :=
  WeightedPaths.full (step E) (fun _ => True) (fun _ _ _ => True) r n x y

/-- The same path sum, restricted to a finite box at every future time. -/
noncomputable def boundedKernel (E : Environment) (B r n x y : ℕ) : ℝ :=
  WeightedPaths.total (step E) (fun _ => True) (fun _ _ _ => True) (Fin.val : Fin B → ℕ) r n x y

/-- All independent particle paths ending at y and surviving every update. -/
noncomputable def killed (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N) : ℝ :=
  WeightedPaths.full (independentStep E) StrictMono (SurvivesStep E) r n x y

noncomputable def boundedKilled (E : Environment) {N : ℕ}
    (B r n : ℕ) (x y : Config N) : ℝ :=
  WeightedPaths.total (independentStep E) StrictMono (SurvivesStep E) (embedConfig B) r n x y

/-- Nonzero single-particle histories have exact finite support for a fixed endpoint. -/
theorem kernel_hasSum_bounded (E : Environment) (B r n x y : ℕ) (hy : y < B) :
    HasSum (fun p : History ℕ n => WeightedPaths.term (step E) (fun _ => True)
      (fun _ _ _ => True) id r x y p) (boundedKernel E B r n x y) := by
  apply WeightedPaths.full_hasSum_total _ _ _ (step_mono E) _ Fin.val_injective
  intro z hz
  exact ⟨⟨z, hz.trans_lt hy⟩, rfl⟩

theorem kernel_eq_bounded (E : Environment) (B r n x y : ℕ) (hy : y < B) :
    kernel E r n x y = boundedKernel E B r n x y :=
  (kernel_hasSum_bounded E B r n x y hy).tsum_eq

/-- No nonzero independent path to y can leave the box containing y.
The series is proved summable and equal to the finite weighted path sum. -/
theorem killed_hasSum_bounded (E : Environment) {N : ℕ} (B r n : ℕ)
    (x y : Config N) (hy : ∀ i, y i < B) :
    HasSum (fun p : History (Config N) n =>
      WeightedPaths.term (independentStep E) StrictMono (SurvivesStep E) id r x y p)
      (boundedKilled E B r n x y) := by
  apply WeightedPaths.full_hasSum_total _ _ _ (independentStep_mono E) _
    (embedConfig_injective B)
  intro z hzy
  exact ⟨fun i => ⟨z i, (hzy i).trans_lt (hy i)⟩, rfl⟩

theorem killed_eq_bounded (E : Environment) {N : ℕ} (B r n : ℕ)
    (x y : Config N) (hy : ∀ i, y i < B) :
    killed E r n x y = boundedKilled E B r n x y :=
  (killed_hasSum_bounded E B r n x y hy).tsum_eq

@[simp] theorem boundedKernel_zero (E : Environment) (B r x y : ℕ) :
    boundedKernel E B r 0 x y = if x = y then 1 else 0 := by
  simp [boundedKernel]

theorem boundedKernel_succ (E : Environment) (B r n x y : ℕ) :
    boundedKernel E B r (n + 1) x y =
      ∑ z : Fin B, step E r x z.val * boundedKernel E B (r + 1) n z.val y := by
  simp only [boundedKernel, WeightedPaths.total_succ, ite_true]

@[simp] theorem boundedKilled_zero (E : Environment) {N : ℕ} (B r : ℕ)
    (x y : Config N) (hx : StrictMono x) :
    boundedKilled E B r 0 x y = if x = y then 1 else 0 := by
  simp [boundedKilled, hx]

theorem boundedKilled_succ (E : Environment) {N : ℕ} (B r n : ℕ) (x y : Config N) :
    boundedKilled E B r (n + 1) x y =
      ∑ z : Fin N → Fin B, killedStep E r x (embedConfig B z) *
        boundedKilled E B (r + 1) n (embedConfig B z) y := by
  simp only [boundedKilled, WeightedPaths.total_succ, killedStep, ite_mul, zero_mul]

/-- Equations (5) and (6) at every absolute time: all configurations remain
strictly ordered, and each geometric update has disjoint staircase paths. -/
theorem survives_iff_collision_rules (E : Environment) {N n : ℕ} (r : ℕ)
    (x : Config N) (p : History (Config N) n) :
    WeightedPaths.Survives StrictMono (SurvivesStep E) id r x p ↔
      (∀ k, k ≤ n → StrictMono (WeightedPaths.stateAt id x p k)) ∧
      ∀ k, k < n → E.geometric (r + k) = true →
        Geometric.StaircaseSurvives (WeightedPaths.stateAt id x p k)
          (WeightedPaths.stateAt id x p (k + 1)) := by
  rw [WeightedPaths.survives_iff_updates]
  constructor
  · rintro ⟨hend, hsafe⟩
    have hstrict : ∀ k, k ≤ n → StrictMono (WeightedPaths.stateAt id x p k) := by
      intro k hk
      by_cases hkn : k = n
      · subst k
        simpa using hend
      · exact (survivesStep_strictMono E (r + k) _ _ (hsafe k (by omega))).1
    refine ⟨hstrict, ?_⟩
    intro k hk hgeo
    apply (Geometric.staircase_survives_iff_interlaces _ _ (hstrict k hk.le)).mpr
    have h := (hsafe k hk).2
    simpa [hgeo] using h
  · rintro ⟨hstrict, hgeo⟩
    refine ⟨?_, ?_⟩
    · simpa using hstrict n le_rfl
    · intro k hk
      refine ⟨hstrict k hk.le, ?_⟩
      cases h : E.geometric (r + k) with
      | false => simpa [h] using hstrict (k + 1) (by omega)
      | true =>
        have hs := hgeo k hk h
        simpa [h] using
          (Geometric.staircase_survives_iff_interlaces _ _ (hstrict k hk.le)).mp hs

@[simp] theorem kernel_zero (E : Environment) (r x y : ℕ) :
    kernel E r 0 x y = if x = y then 1 else 0 := by
  rw [kernel_eq_bounded E (y + 1) r 0 x y (by omega)]
  exact boundedKernel_zero E (y + 1) r x y

/-- First-step composition uses the exact endpoint cutoff, even with geometric updates. -/
theorem kernel_succ (E : Environment) (r n x y : ℕ) :
    kernel E r (n + 1) x y =
      ∑ z : Fin (y + 1), step E r x z.val * kernel E (r + 1) n z.val y := by
  rw [kernel_eq_bounded E (y + 1) r (n + 1) x y (by omega), boundedKernel_succ]
  apply Finset.sum_congr rfl
  intro z _
  rw [kernel_eq_bounded E (y + 1) (r + 1) n z.val y (by omega)]

/-- The path-sum kernel's one-step law is exactly Definition 1.2. -/
@[simp] theorem kernel_one (E : Environment) (r x y : ℕ) : kernel E r 1 x y = step E r x y := by
  rw [show 1 = 0 + 1 from rfl, kernel_succ]
  simp only [kernel_zero, mul_ite, mul_one, mul_zero]
  let a : Fin (y + 1) := ⟨y, by omega⟩
  have hz (z : Fin (y + 1)) : z.val = y ↔ z = a :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp only [hz]
  simp [a]

end Mixed
