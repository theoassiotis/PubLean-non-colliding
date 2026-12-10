module

public import Bernoulli.HarmonicPathSum

/-! Exact concatenation and restriction of finite histories. The total length
is written m+n so that recursion on the prefix length n is definitional. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Bernoulli (History)
open scoped ENNReal

namespace WeightedPaths

def splitHistory (S : Type) : (n m : ℕ) → History S (m + n) ≃ History S n × History S m
  | 0, _ =>
    { toFun := fun q => ((), q)
      invFun := fun q => q.2
      left_inv := fun _ => rfl
      right_inv := fun q => by obtain ⟨p, q⟩ := q; cases p; rfl }
  | n + 1, m =>
    ((Equiv.refl S).prodCongr (splitHistory S n m)).trans
      (Equiv.prodAssoc S (History S n) (History S m)).symm

def append {S : Type} {n m : ℕ} (p : History S n) (q : History S m) : History S (m + n) :=
  (splitHistory S n m).symm (p, q)

def prefixHistory {S : Type} (n m : ℕ) (p : History S (m + n)) : History S n :=
  (splitHistory S n m p).1

@[simp] theorem prefix_append {S : Type} {n m : ℕ} (p : History S n) (q : History S m) :
    prefixHistory n m (append p q) = p := by
  exact congrArg Prod.fst ((splitHistory S n m).apply_symm_apply (p, q))

theorem endpoint_append {S : Type} {n m : ℕ} (x : S) (p : History S n) (q : History S m) :
    endpoint id x (append p q) = endpoint id (endpoint id x p) q := by
  induction n generalizing x with
  | zero => cases p; rfl
  | succ n ih => obtain ⟨z, p⟩ := p; exact ih z p

theorem weight_append {S : Type} (W : ℕ → S → S → ℝ) {n m : ℕ}
    (r : ℕ) (x : S) (p : History S n) (q : History S m) :
    weight W id r x (append p q) =
      weight W id r x p * weight W id (r + n) (endpoint id x p) q := by
  induction n generalizing r x with
  | zero => cases p; simp [append, splitHistory, weight, endpoint]
  | succ n ih =>
    obtain ⟨z, p⟩ := p
    change W r x z * weight W id (r + 1) z (append p q) =
      (W r x z * weight W id (r + 1) z p) * weight W id (r + (n + 1)) (endpoint id z p) q
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 n, mul_assoc]

theorem survives_start {S : Type} (initial : S → Prop) (safe : ℕ → S → S → Prop)
    (hsafe : ∀ r x z, safe r x z → initial x) {n : ℕ}
    (r : ℕ) (x : S) (p : History S n) (hp : Survives initial safe id r x p) : initial x := by
  cases n with
  | zero => exact hp
  | succ n => exact hsafe r x p.1 hp.1

theorem survives_append {S : Type} (initial : S → Prop) (safe : ℕ → S → S → Prop)
    (hsafe : ∀ r x z, safe r x z → initial x) {n m : ℕ}
    (r : ℕ) (x : S) (p : History S n) (q : History S m) :
    Survives initial safe id r x (append p q) ↔
      Survives initial safe id r x p ∧ Survives initial safe id (r + n) (endpoint id x p) q := by
  induction n generalizing r x with
  | zero =>
    cases p
    change Survives initial safe id r x q ↔ initial x ∧ Survives initial safe id (r + 0) x q
    simp only [Nat.add_zero]
    exact ⟨fun h => ⟨survives_start initial safe hsafe r x q h, h⟩, And.right⟩
  | succ n ih =>
    obtain ⟨z, p⟩ := p
    change safe r x z ∧ Survives initial safe id (r + 1) z (append p q) ↔
      (safe r x z ∧ Survives initial safe id (r + 1) z p) ∧
        Survives initial safe id (r + (n + 1)) (endpoint id z p) q
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 n, and_assoc]

theorem harmonicWeight_append {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (initial : S → Prop)
    (safe : ℕ → S → S → Prop) (hsafe : ∀ r x z, safe r x z → initial x)
    (H : S → ℝ≥0∞) {n m : ℕ} (r : ℕ) (x : S) (p : History S n) (q : History S m) :
    harmonicWeight W initial safe H r x (append p q) =
      if Survives initial safe id r x p then ENNReal.ofReal (weight W id r x p) *
        harmonicWeight W initial safe H (r + n) (endpoint id x p) q else 0 := by
  unfold harmonicWeight
  rw [survives_append initial safe hsafe, weight_append, endpoint_append,
    ENNReal.ofReal_mul (weight_nonneg W hW id r x p)]
  by_cases hp : Survives initial safe id r x p <;>
    by_cases hq : Survives initial safe id (r + n) (endpoint id x p) q <;>
      simp [hp, hq, mul_assoc]

theorem harmonicWeight_sum_append {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (initial : S → Prop)
    (safe : ℕ → S → S → Prop)
    (hsafe₁ : ∀ r x z, safe r x z → initial x)
    (hsafe₂ : ∀ r x z, safe r x z → initial z) (H : S → ℝ≥0∞)
    (hrow : ∀ r x, (∑' z, if safe r x z then ENNReal.ofReal (W r x z) * H z else 0) =
      if initial x then H x else 0) {n m : ℕ} (r : ℕ) (x : S) (p : History S n) :
    (∑' q : History S m, harmonicWeight W initial safe H r x (append p q)) =
      harmonicWeight W initial safe H r x p := by
  simp_rw [harmonicWeight_append W hW initial safe hsafe₁]
  by_cases hp : Survives initial safe id r x p
  · have hy := (survives_iff_updates initial safe id r x p).mp hp |>.1
    simp only [hp, ite_true, ENNReal.tsum_mul_left]
    rw [harmonicWeight_total W hW initial safe H hsafe₂ hrow]
    simp only [hy, ite_true, harmonicWeight, hp]
  · simp [hp, harmonicWeight]

/-- A prefix fiber is exactly the unrestricted space of suffix histories. -/
theorem sum_prefix_fiber {S : Type} {n m : ℕ} (F : History S (m + n) → ℝ≥0∞)
    (p : History S n) :
    (∑' a : History S (m + n), @ite ℝ≥0∞ (p = prefixHistory n m a) (Classical.propDecidable _) (F a) 0) =
      ∑' q : History S m, F (append p q) := by
  rw [← (splitHistory S n m).symm.tsum_eq]
  rw [tsum_prod']
  have he (a : History S n) (q : History S m) :
      (@ite ℝ≥0∞ (p = prefixHistory n m ((splitHistory S n m).symm (a, q)))
        (Classical.propDecidable _) (F ((splitHistory S n m).symm (a, q))) 0) =
      if p = a then F (append a q) else 0 := by
    change (if p = prefixHistory n m (append a q) then F (append a q) else 0) = _
    rw [prefix_append]
  simp_rw [he]
  rw [tsum_eq_single p]
  · simp
  · intro a ha
    simp [Ne.symm ha]

end WeightedPaths
