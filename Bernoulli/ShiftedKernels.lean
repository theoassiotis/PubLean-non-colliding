module
public import Bernoulli.Lemma41

/-! Temporal reindexing preserves the actual independent killed path sums. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace WeightedPaths

theorem weight_time_shift {S : Type} (W V : ℕ → S → S → ℝ) (r : ℕ)
    (h : ∀ k x y, V k x y = W (r + k) x y) (k n : ℕ) (x : S) (p : Bernoulli.History S n) :
    weight V id k x p = weight W id (r + k) x p := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨z, p⟩ := p
    simp only [weight, h, ih, Nat.add_assoc]

theorem survives_time_shift {S : Type} (I : S → Prop) (safe other : ℕ → S → S → Prop) (r : ℕ)
    (h : ∀ k x y, other k x y ↔ safe (r + k) x y)
    (k n : ℕ) (x : S) (p : Bernoulli.History S n) :
    Survives I other id k x p ↔ Survives I safe id (r + k) x p := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨z, p⟩ := p
    simp only [Survives, h, ih, Nat.add_assoc]

end WeightedPaths
namespace CollisionTail

theorem Discrete.shift_step (E : Discrete) (r k x y : ℕ) :
    Mixed.step (E.shift r).toMixed k x y = Mixed.step E.toMixed (r + k) x y := by
  simp only [Mixed.step, Mixed.Environment.toGeometric, Discrete.toMixed, Discrete.shift,
    Bernoulli.step, Geometric.step, Geometric.jumpWeight, Geometric.tail, Geometric.jumpFactor]

theorem Discrete.shift_killed (E : Discrete) {N : ℕ} (r k n : ℕ) (x y : Fin N → ℕ) :
    Mixed.killed (E.shift r).toMixed k n x y = Mixed.killed E.toMixed (r + k) n x y := by
  unfold Mixed.killed WeightedPaths.full
  apply tsum_congr
  intro p
  unfold WeightedPaths.term
  have hw := WeightedPaths.weight_time_shift (Mixed.independentStep E.toMixed)
    (Mixed.independentStep (E.shift r).toMixed) r
    (fun k x y => by simp only [Mixed.independentStep, E.shift_step]) k n x p
  have hs := WeightedPaths.survives_time_shift StrictMono (Mixed.SurvivesStep E.toMixed)
    (Mixed.SurvivesStep (E.shift r).toMixed) r (fun _ _ _ => Iff.rfl) k n x p
  rw [hs, hw]

theorem Discrete.shift_survival (E : Discrete) {N : ℕ} (r k n : ℕ) (x : Fin N → ℕ) :
    Mixed.survivalProbability (E.shift r).toMixed k n x = Mixed.survivalProbability E.toMixed (r + k) n x := by
  rw [← (Mixed.killed_hasSum_survival (E.shift r).toMixed k n x).tsum_eq,
    ← (Mixed.killed_hasSum_survival E.toMixed (r + k) n x).tsum_eq]
  exact tsum_congr (fun y => E.shift_killed r k n x y)

theorem nat_sub_tendsto_atTop (r : ℕ) : Tendsto (fun s : ℕ => s - r) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b + r)] with s hs
  exact le_tsub_of_add_le_right hs

theorem nnreal_sub_tendsto_atTop (r : ℝ≥0) : Tendsto (fun s : ℝ≥0 => s - r) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b + r)] with s hs
  exact le_tsub_of_add_le_right hs

end CollisionTail
