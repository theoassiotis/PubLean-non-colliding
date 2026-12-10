module

public import Bernoulli.Single
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Finite histories, and exact finite truncation of monotone weighted paths. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedPaths

open Bernoulli (History)

/-- Apply a map to every entry in a finite history. -/
def mapHistory {A B : Type} (f : A → B) : {n : ℕ} → History A n → History B n
  | 0, _ => ()
  | _ + 1, (a, p) => (f a, mapHistory f p)

theorem mapHistory_injective {A B : Type} (f : A → B) (hf : Function.Injective f)
    (n : ℕ) : Function.Injective (@mapHistory A B f n) := by
  intro p q h
  induction n with
  | zero => cases p; cases q; rfl
  | succ n ih =>
    obtain ⟨a, p⟩ := p
    obtain ⟨b, q⟩ := q
    change (f a, mapHistory f p) = (f b, mapHistory f q) at h
    exact Prod.ext (hf (congrArg Prod.fst h)) (ih (congrArg Prod.snd h))

def endpoint {S A : Type} (embed : A → S) : {n : ℕ} → S → History A n → S
  | 0, x, _ => x
  | _ + 1, _, (a, p) => endpoint embed (embed a) p

noncomputable def weight {S A : Type} (W : ℕ → S → S → ℝ) (embed : A → S) :
    {n : ℕ} → ℕ → S → History A n → ℝ
  | 0, _, _, _ => 1
  | _ + 1, r, x, (a, p) => W r x (embed a) * weight W embed (r + 1) (embed a) p

/-- The endpoint must satisfy `initial`, and every update must satisfy `safe`.
In the applications `safe` itself includes the chamber condition at the start. -/
def Survives {S A : Type} (initial : S → Prop) (safe : ℕ → S → S → Prop)
    (embed : A → S) : {n : ℕ} → ℕ → S → History A n → Prop
  | 0, _, x, _ => initial x
  | _ + 1, r, x, (a, p) => safe r x (embed a) ∧ Survives initial safe embed (r + 1) (embed a) p

/-- Endpoint and survival are imposed independently of any determinant. -/
noncomputable def term {S A : Type} (W : ℕ → S → S → ℝ) (initial : S → Prop)
    (safe : ℕ → S → S → Prop) (embed : A → S) {n : ℕ} (r : ℕ) (x y : S)
    (p : History A n) : ℝ :=
  if endpoint embed x p = y ∧ Survives initial safe embed r x p then weight W embed r x p else 0

noncomputable def total {S A : Type} [Fintype A] (W : ℕ → S → S → ℝ)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (embed : A → S)
    (r n : ℕ) (x y : S) : ℝ := ∑ p : History A n, term W initial safe embed r x y p

/-- Total weight over every history in the full (possibly infinite) state space. -/
noncomputable def full {S : Type} (W : ℕ → S → S → ℝ) (initial : S → Prop)
    (safe : ℕ → S → S → Prop) (r n : ℕ) (x y : S) : ℝ :=
  ∑' p : History S n, term W initial safe id r x y p

@[simp] theorem total_zero {S A : Type} [Fintype A] (W : ℕ → S → S → ℝ)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (embed : A → S)
    (r : ℕ) (x y : S) :
    total W initial safe embed r 0 x y = if x = y ∧ initial x then 1 else 0 := by
  simp only [total, term, endpoint, Survives, weight, Fintype.sum_unique]
  rfl

theorem total_succ {S A : Type} [Fintype A] (W : ℕ → S → S → ℝ)
    (initial : S → Prop) (safe : ℕ → S → S → Prop) (embed : A → S)
    (r n : ℕ) (x y : S) :
    total W initial safe embed r (n + 1) x y =
      ∑ a : A, if safe r x (embed a) then
        W r x (embed a) * total W initial safe embed (r + 1) n (embed a) y else 0 := by
  simp only [total, Fintype.sum_prod_type, term, endpoint, Survives, weight]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : safe r x (embed a)
  · simp only [h, true_and, ite_true, Finset.mul_sum, mul_ite, mul_zero]
  · simp [h]

theorem endpoint_map {S A : Type} (embed : A → S) {n : ℕ} (x : S) (p : History A n) :
    endpoint id x (mapHistory embed p) = endpoint embed x p := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => obtain ⟨a, p⟩ := p; exact ih (embed a) p

theorem weight_map {S A : Type} (W : ℕ → S → S → ℝ) (embed : A → S) {n : ℕ}
    (r : ℕ) (x : S) (p : History A n) :
    weight W id r x (mapHistory embed p) = weight W embed r x p := by
  induction n generalizing r x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, p⟩ := p
    exact congrArg (W r x (embed a) * ·) (ih (r + 1) (embed a) p)

theorem survives_map {S A : Type} (initial : S → Prop) (safe : ℕ → S → S → Prop)
    (embed : A → S) {n : ℕ} (r : ℕ) (x : S) (p : History A n) :
    Survives initial safe id r x (mapHistory embed p) ↔ Survives initial safe embed r x p := by
  induction n generalizing r x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, p⟩ := p
    exact and_congr Iff.rfl (ih (r + 1) (embed a) p)

theorem term_map {S A : Type} (W : ℕ → S → S → ℝ) (initial : S → Prop)
    (safe : ℕ → S → S → Prop) (embed : A → S) {n : ℕ} (r : ℕ) (x y : S)
    (p : History A n) :
    term W initial safe id r x y (mapHistory embed p) = term W initial safe embed r x y p := by
  simp only [term, endpoint_map, survives_map, weight_map]

/-- Nonzero monotone paths cannot overshoot their terminal state. -/
theorem le_endpoint_of_weight_ne_zero {S : Type} [Preorder S] (W : ℕ → S → S → ℝ)
    (hmono : ∀ r x z, W r x z ≠ 0 → x ≤ z) {n : ℕ} (r : ℕ) (x : S)
    (p : History S n) (hp : weight W id r x p ≠ 0) : x ≤ endpoint id x p := by
  induction n generalizing r x with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨z, p⟩ := p
    have hn := mul_ne_zero_iff.mp hp
    exact (hmono r x z hn.1).trans (ih (r + 1) z p hn.2)

/-- Every nonzero path ending at y lifts to any finite state space containing
all states below y. This is the exact support argument behind truncation. -/
theorem lift_history {S A : Type} [Preorder S] (W : ℕ → S → S → ℝ)
    (hmono : ∀ r x z, W r x z ≠ 0 → x ≤ z) (embed : A → S) {n : ℕ}
    (r : ℕ) (x y : S) (p : History S n)
    (hend : endpoint id x p = y) (hp : weight W id r x p ≠ 0)
    (hcover : ∀ z, z ≤ y → z ∈ Set.range embed) :
    ∃ q : History A n, mapHistory embed q = p := by
  induction n generalizing r x with
  | zero => refine ⟨(), ?_⟩; cases p; rfl
  | succ n ih =>
    obtain ⟨z, p⟩ := p
    have hn := mul_ne_zero_iff.mp hp
    have hzy : z ≤ y := by
      rw [← hend]
      exact le_endpoint_of_weight_ne_zero W hmono (r + 1) z p hn.2
    obtain ⟨a, ha⟩ := hcover z hzy
    obtain ⟨q, hq⟩ := ih (r + 1) z p hend hn.2
    refine ⟨(a, q), ?_⟩
    change (embed a, mapHistory embed q) = (z, p)
    exact Prod.ext ha hq

/-- The unrestricted path series has the exact finite sum as its sum.
In particular, summability is proved, rather than inferred from `tsum`. -/
theorem full_hasSum_total {S A : Type} [Preorder S] [Fintype A]
    (W : ℕ → S → S → ℝ) (initial : S → Prop) (safe : ℕ → S → S → Prop)
    (hmono : ∀ r x z, W r x z ≠ 0 → x ≤ z) (embed : A → S)
    (hinj : Function.Injective embed) (r n : ℕ) (x y : S)
    (hcover : ∀ z, z ≤ y → z ∈ Set.range embed) :
    HasSum (fun p : History S n => term W initial safe id r x y p)
      (total W initial safe embed r n x y) := by
  have hz : ∀ p : History S n, p ∉ Set.range (@mapHistory A S embed n) →
      term W initial safe id r x y p = 0 := by
    intro p hout
    by_contra hn
    unfold term at hn
    split_ifs at hn with h
    · exact hout (lift_history W hmono embed r x y p h.1 hn hcover)
    · exact hn rfl
  apply (mapHistory_injective embed hinj n).hasSum_iff hz |>.mp
  simpa only [Function.comp_def, term_map, total] using
    hasSum_fintype (fun p : History A n => term W initial safe embed r x y p)

theorem full_eq_total {S A : Type} [Preorder S] [Fintype A]
    (W : ℕ → S → S → ℝ) (initial : S → Prop) (safe : ℕ → S → S → Prop)
    (hmono : ∀ r x z, W r x z ≠ 0 → x ≤ z) (embed : A → S)
    (hinj : Function.Injective embed) (r n : ℕ) (x y : S)
    (hcover : ∀ z, z ≤ y → z ∈ Set.range embed) :
    full W initial safe r n x y = total W initial safe embed r n x y :=
  (full_hasSum_total W initial safe hmono embed hinj r n x y hcover).tsum_eq

/-- State after k updates, held constant after the history ends. -/
def stateAt {S A : Type} (embed : A → S) : {n : ℕ} → S → History A n → ℕ → S
  | 0, x, _, _ => x
  | _ + 1, x, _, 0 => x
  | _ + 1, _, (a, p), k + 1 => stateAt embed (embed a) p k

@[simp] theorem stateAt_zero {S A : Type} (embed : A → S) {n : ℕ}
    (x : S) (p : History A n) : stateAt embed x p 0 = x := by cases n <;> rfl

@[simp] theorem stateAt_end {S A : Type} (embed : A → S) {n : ℕ}
    (x : S) (p : History A n) : stateAt embed x p n = endpoint embed x p := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => obtain ⟨a, p⟩ := p; exact ih (embed a) p

/-- The recursive survival predicate checks every update at its absolute time. -/
theorem survives_iff_updates {S A : Type} (initial : S → Prop)
    (safe : ℕ → S → S → Prop) (embed : A → S) {n : ℕ}
    (r : ℕ) (x : S) (p : History A n) :
    Survives initial safe embed r x p ↔
      initial (endpoint embed x p) ∧ ∀ k, k < n →
        safe (r + k) (stateAt embed x p k) (stateAt embed x p (k + 1)) := by
  induction n generalizing r x with
  | zero => simp [Survives, endpoint]
  | succ n ih =>
    obtain ⟨a, p⟩ := p
    rw [Survives, ih]
    constructor
    · rintro ⟨hfirst, hlast, htail⟩
      refine ⟨hlast, ?_⟩
      intro k hk
      cases k with
      | zero => simpa [stateAt] using hfirst
      | succ k =>
        have h := htail k (by omega)
        simpa only [stateAt, Nat.add_assoc, Nat.add_comm 1] using h
    · rintro ⟨hlast, hall⟩
      refine ⟨?_, hlast, ?_⟩
      · simpa [stateAt] using hall 0 (by omega)
      · intro k hk
        have h := hall (k + 1) (by omega)
        simpa only [stateAt, Nat.add_assoc, Nat.add_comm 1] using h

end WeightedPaths
