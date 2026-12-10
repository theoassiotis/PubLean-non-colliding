module

public import Bernoulli.MixedPaths
public import Bernoulli.FiniteCauchyBinet

/-! Equation (230) for arbitrary finite mixed Bernoulli/geometric horizons. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace Mixed

/-- Unordered intermediate configurations contribute zero, by the independently
defined one-step survival rule. -/
theorem boundedKilled_succ_sorted (E : Environment) {N : ℕ} (B r n : ℕ)
    (x y : Config N) :
    boundedKilled E B r (n + 1) x y =
      ∑ z : FiniteCauchyBinet.Increasing N B,
        killedStep E r x (embedConfig B z.val) *
          boundedKilled E B (r + 1) n (embedConfig B z.val) y := by
  rw [boundedKilled_succ]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro z hz
    have hn : ¬ StrictMono z := fun h => hz ⟨⟨z, h⟩, rfl⟩
    have hs : ¬ SurvivesStep E r x (embedConfig B z) := by
      intro h
      exact hn ((embedConfig_strictMono_iff z).mp (survivesStep_strictMono E r x _ h).2)
    simp [killedStep, hs]
  · intro z
    rfl

/-- The finite-box identity follows from one-step identities and finite Cauchy--Binet. -/
theorem bounded_killed_eq_det (E : Environment) {N : ℕ} (B r n : ℕ)
    (x y : Config N) (hx : StrictMono x) (hy : StrictMono y) :
    boundedKilled E B r n x y =
      (Matrix.of fun i j => boundedKernel E B r n (x i) (y j)).det := by
  induction n generalizing r x with
  | zero =>
    rw [boundedKilled_zero E B r x y hx]
    simp only [boundedKernel_zero]
    exact (Bernoulli.det_delta x y hx hy).symm
  | succ n ih =>
    rw [boundedKilled_succ_sorted]
    have hCB : (Matrix.of fun i j => boundedKernel E B r (n + 1) (x i) (y j)).det =
        ∑ z : FiniteCauchyBinet.Increasing N B,
          (Matrix.of fun i j => step E r (x i) (z.val j).val).det *
          (Matrix.of fun i j => boundedKernel E B (r + 1) n (z.val i).val (y j)).det := by
      simpa only [Matrix.of_apply, ← boundedKernel_succ] using
        FiniteCauchyBinet.determinant_comp
          (Matrix.of fun (i : Fin N) (z : Fin B) => step E r (x i) z.val)
          (Matrix.of fun (z : Fin B) (j : Fin N) => boundedKernel E B (r + 1) n z.val (y j))
    rw [hCB]
    apply Finset.sum_congr rfl
    intro z _
    have hz : StrictMono (embedConfig B z.val) := (embedConfig_strictMono_iff z.val).mpr z.property
    rw [one_step_karlin_mcgregor E r x (embedConfig B z.val) hx hz,
      ih (r + 1) (embedConfig B z.val) hz]
    rfl

/-- Full mixed Karlin--McGregor identity: both sides use the same unrestricted
single-particle path sums. Exact finite support justifies the finite-box proof. -/
theorem killed_eq_det (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N)
    (hx : StrictMono x) (hy : StrictMono y) :
    killed E r n x y = (Matrix.of fun i j => kernel E r n (x i) (y j)).det := by
  let B := (∑ i, y i) + 1
  have hB : ∀ i, y i < B := by
    intro i
    have hi : y i ≤ ∑ j, y j := Finset.single_le_sum (fun j _ => Nat.zero_le (y j)) (Finset.mem_univ i)
    dsimp [B]
    omega
  rw [killed_eq_bounded E B r n x y hB, bounded_killed_eq_det E B r n x y hx hy]
  congr 1
  ext i j
  exact (kernel_eq_bounded E B r n (x i) (y j) (hB j)).symm

noncomputable def transition (E : Environment) (r s x y : ℕ) : ℝ :=
  if r ≤ s then kernel E r (s - r) x y else 0

noncomputable def killedTransition (E : Environment) {N : ℕ} (r s : ℕ)
    (x y : Config N) : ℝ := if r ≤ s then killed E r (s - r) x y else 0

/-- Lemma 3.8, equation (230), for all discrete-time Bernoulli/geometric mixtures,
all particle numbers, ordered endpoints, and absolute times r ≤ s.
The zero-length horizon is included. -/
theorem lemma_3_8 (E : Environment) {N : ℕ} (r s : ℕ) (hrs : r ≤ s)
    (x y : Config N) (hx : StrictMono x) (hy : StrictMono y) :
    killedTransition E r s x y =
      (Matrix.of fun i j => transition E r s (x i) (y j)).det := by
  simp only [killedTransition, transition, ite_eq_left hrs]
  exact killed_eq_det E r (s - r) x y hx hy

end Mixed
