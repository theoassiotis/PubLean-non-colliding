module

public import Bernoulli.Single
public import Mathlib.Order.Preorder.Finite

/-!
Bernoulli-only Lemma 3.8 of arXiv:2606.27261v1.
The killed transition is defined independently of any determinant, by summing
independent path weights subject to the strict chamber condition at every time.
-/
@[expose] public section

set_option autoImplicit false

namespace Bernoulli

abbrev Config (N : ℕ) := Fin N → ℕ

/-- The strict discrete Weyl chamber in Definition 1.6. -/
def InChamber {N : ℕ} (x : Config N) : Prop := StrictMono x

/-- Simultaneous independent Bernoulli choices. -/
def move {N : ℕ} (x : Config N) (b : Fin N → Bool) : Config N :=
  fun i => advance (x i) (b i)

/-- The full terminal configuration of a collection of independent paths. -/
def jointEndpoint {N : ℕ} : {n : ℕ} → Config N → History (Fin N → Bool) n → Config N
  | 0, x, _ => x
  | _ + 1, x, (b, p) => jointEndpoint (move x b) p

/-- The product of all independent particle transition weights along the paths. -/
def jointWeight (E : Environment) {N : ℕ} :
    {n : ℕ} → ℕ → Config N → History (Fin N → Bool) n → ℝ
  | 0, _, _, _ => 1
  | _ + 1, r, x, (b, p) =>
      (∏ i, choiceWeight E r (x i) (b i)) * jointWeight E (r + 1) (move x b) p

/-- Survival includes both endpoints and every intermediate configuration. -/
def Survives {N : ℕ} : {n : ℕ} → Config N → History (Fin N → Bool) n → Prop
  | 0, x, _ => InChamber x
  | _ + 1, x, (b, p) => InChamber x ∧ Survives (move x b) p

/-- Configuration after `k` updates (constant past the end of the history). -/
def configurationAt {N : ℕ} :
    {n : ℕ} → Config N → History (Fin N → Bool) n → ℕ → Config N
  | 0, x, _, _ => x
  | _ + 1, x, _, 0 => x
  | _ + 1, x, (b, p), k + 1 => configurationAt (move x b) p k

@[simp] theorem configurationAt_zero {N n : ℕ} (x : Config N)
    (p : History (Fin N → Bool) n) : configurationAt x p 0 = x := by
  cases n <;> rfl

/-- The independent definition of the killed transition: no determinants occur. -/
noncomputable def killed (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N) : ℝ :=
  by
    classical
    exact ∑ p : History (Fin N → Bool) n,
      if jointEndpoint x p = y ∧ Survives x p then jointWeight E r x p else 0


/-- Projection of a collection of independent paths onto one particle. -/
def particleHistory {N : ℕ} (i : Fin N) :
    {n : ℕ} → History (Fin N → Bool) n → History Bool n
  | 0, _ => ()
  | _ + 1, (b, p) => (b i, particleHistory i p)

theorem jointEndpoint_apply {N n : ℕ} (x : Config N)
    (p : History (Fin N → Bool) n) (i : Fin N) :
    jointEndpoint x p i = endpoint (x i) (particleHistory i p) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, p⟩ := p
    exact ih (move x b) p

/-- The path weight is exactly the product of the single-particle path weights
used to define `kernel`, which makes independence explicit. -/
theorem jointWeight_eq_product (E : Environment) {N n : ℕ} (r : ℕ) (x : Config N)
    (p : History (Fin N → Bool) n) :
    jointWeight E r x p = ∏ i, pathWeight E r (x i) (particleHistory i p) := by
  induction n generalizing r x with
  | zero => simp [jointWeight, pathWeight]
  | succ n ih =>
    obtain ⟨b, p⟩ := p
    simp only [jointWeight, ih, particleHistory, pathWeight, Finset.prod_mul_distrib, move]

theorem jointWeight_nonneg (E : Environment) {N n : ℕ} (r : ℕ) (x : Config N)
    (p : History (Fin N → Bool) n) : 0 ≤ jointWeight E r x p := by
  rw [jointWeight_eq_product]
  exact Finset.prod_nonneg (fun i _ => pathWeight_nonneg E r (x i) (particleHistory i p))

theorem jointWeight_total (E : Environment) {N : ℕ} (r n : ℕ) (x : Config N) :
    ∑ p : History (Fin N → Bool) n, jointWeight E r x p = 1 := by
  induction n generalizing r x with
  | zero => simp [jointWeight]
  | succ n ih =>
    simp only [Fintype.sum_prod_type, jointWeight, ← Finset.mul_sum, ih, mul_one]
    rw [← Fintype.prod_sum]
    simp

/-- The killed path sum is a nonnegative weight. -/
theorem killed_nonneg (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N) :
    0 ≤ killed E r n x y := by
  classical
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact jointWeight_nonneg E r x p
  · exact le_refl 0

/-- The recursion defining survival is precisely the condition at every integer time. -/
theorem survives_iff_all_times {N n : ℕ} (x : Config N)
    (p : History (Fin N → Bool) n) :
    Survives x p ↔ ∀ k, k ≤ n → InChamber (configurationAt x p k) := by
  induction n generalizing x with
  | zero => simp [Survives, configurationAt]
  | succ n ih =>
    obtain ⟨b, p⟩ := p
    rw [Survives, ih]
    constructor
    · rintro ⟨hx, hp⟩ k hk
      cases k with
      | zero => exact hx
      | succ k => exact hp k (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun k hk => h (k + 1) (by omega)⟩

/-- Equation (5) when all updates are Bernoulli: survival means that no absolute
integer time `r < t ≤ r+n` is an exit from the chamber. The starting state is ordered. -/
theorem survives_iff_no_exit {N n : ℕ} (r : ℕ) (x : Config N)
    (hx : InChamber x) (p : History (Fin N → Bool) n) :
    Survives x p ↔
      ∀ t, r < t → t ≤ r + n → InChamber (configurationAt x p (t - r)) := by
  rw [survives_iff_all_times]
  constructor
  · intro h t _ ht
    exact h (t - r) (by omega)
  · intro h k hk
    cases k with
    | zero => simpa [configurationAt] using hx
    | succ k =>
      have ht := h (r + (k + 1)) (by omega) (by omega)
      simpa using ht

@[simp] theorem killed_zero (E : Environment) {N : ℕ} (r : ℕ) (x y : Config N)
    (hx : InChamber x) : killed E r 0 x y = if x = y then 1 else 0 := by
  classical
  simp +instances [killed, jointEndpoint, Survives, jointWeight, hx]

theorem killed_of_not_chamber (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N)
    (hx : ¬ InChamber x) : killed E r n x y = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro p _
  have hs : ¬ Survives x p := by
    intro h
    have := (survives_iff_all_times x p).mp h 0 (Nat.zero_le n)
    exact hx (by simpa using this)
  simp [hs]

/-- First-step decomposition of the independently defined killed path sum. -/
theorem killed_succ (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N)
    (hx : InChamber x) :
    killed E r (n + 1) x y =
      ∑ b : Fin N → Bool, (∏ i, choiceWeight E r (x i) (b i)) *
        killed E (r + 1) n (move x b) y := by
  classical
  simp only [killed, Fintype.sum_prod_type, jointEndpoint, Survives, jointWeight]
  simp +instances [hx, Finset.mul_sum, mul_ite]

/-- Starting from a strict configuration, a unit stay/jump update is weakly ordered. -/
theorem move_monotone {N : ℕ} (x : Config N) (hx : InChamber x) (b : Fin N → Bool) :
    Monotone (move x b) := by
  intro i j hij
  rcases hij.eq_or_lt with h | h
  · subst j; rfl
  · have hlt := hx h
    dsimp [move, advance]
    split_ifs <;> omega

/-- Thus a failed chamber condition creates an actual equality of two coordinates. -/
theorem move_collision {N : ℕ} (x : Config N) (hx : InChamber x) (b : Fin N → Bool)
    (h : ¬ InChamber (move x b)) :
    ∃ i j : Fin N, i ≠ j ∧ move x b i = move x b j := by
  by_contra! hn
  apply h
  exact (move_monotone x hx b).strictMono_of_injective (fun i j hij => by
    by_contra hne
    exact hn i j hne hij)

/-- Determinant expansion over the first independent choices, by multilinearity. -/
theorem det_kernel_succ (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N) :
    Matrix.det (fun i j => kernel E r (n + 1) (x i) (y j)) =
      ∑ b : Fin N → Bool, (∏ i, choiceWeight E r (x i) (b i)) *
        Matrix.det (fun i j => kernel E (r + 1) n (move x b i) (y j)) := by
  classical
  let D := (Matrix.detRowAlternating : (Fin N → ℝ) [⋀^Fin N]→ₗ[ℝ] ℝ).toMultilinearMap
  have hrows : (fun i j => kernel E r (n + 1) (x i) (y j)) =
      (fun i => ∑ b : Bool, choiceWeight E r (x i) b •
        (fun j => kernel E (r + 1) n (advance (x i) b) (y j))) := by
    ext i j
    simp [kernel_succ, Finset.sum_apply, add_comm]
  rw [hrows]
  change D (fun i => ∑ b : Bool, choiceWeight E r (x i) b •
      (fun j => kernel E (r + 1) n (advance (x i) b) (y j))) = _
  rw [D.map_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact D.map_smul_univ (fun i => choiceWeight E r (x i) (b i))
    (fun i j => kernel E (r + 1) n (advance (x i) (b i)) (y j))

/-- At zero duration the determinant is the delta on ordered configurations. -/
theorem det_delta {N : ℕ} (x y : Config N) (hx : InChamber x) (hy : InChamber y) :
    Matrix.det (Matrix.of fun i j => if x i = y j then (1 : ℝ) else 0) =
      if x = y then 1 else 0 := by
  classical
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]
  have hzero (σ : Equiv.Perm (Fin N)) (hσ : σ ≠ 1) :
      (∏ i, if x (σ i) = y i then (1 : ℝ) else 0) = 0 := by
    by_contra hprod
    have heq : ∀ i, x (σ i) = y i := by
      intro i
      by_contra hne
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hne]))
    have hm : StrictMono σ := by
      intro i j hij
      apply hx.lt_iff_lt.mp
      rw [heq, heq]
      exact hy hij
    exact hσ (Equiv.ext (fun i => congrFun hm.eq_id i))
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    by_cases hxy : x = y
    · subst y
      simp
    · rw [ite_eq_right hxy]
      have hi : ∃ i, x i ≠ y i := by
        by_contra! h
        exact hxy (funext h)
      obtain ⟨i, hi⟩ := hi
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · intro σ _ hσ
    rw [hzero σ hσ, mul_zero]
  · simp

/-- The Bernoulli Karlin–McGregor identity for an arbitrary finite duration. -/
theorem killed_eq_det (E : Environment) {N : ℕ} (r n : ℕ) (x y : Config N)
    (hx : InChamber x) (hy : InChamber y) :
    killed E r n x y = Matrix.det (fun i j => kernel E r n (x i) (y j)) := by
  classical
  induction n generalizing r x with
  | zero =>
    rw [killed_zero E r x y hx]
    simp only [kernel_zero]
    exact (det_delta x y hx hy).symm
  | succ n ih =>
    rw [killed_succ E r n x y hx, det_kernel_succ]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : InChamber (move x b)
    · rw [ih (r + 1) (move x b) hb]
    · rw [killed_of_not_chamber E (r + 1) n (move x b) y hb]
      obtain ⟨i, j, hij, heq⟩ := move_collision x hx b hb
      have hd : Matrix.det (fun i j => kernel E (r + 1) n (move x b i) (y j)) = 0 := by
        apply Matrix.det_zero_of_row_eq hij
        funext k
        rw [heq]
      rw [hd]

/-- The single-particle transition between absolute times, using the single-particle kernel. -/
noncomputable def transition (E : Environment) (r s x y : ℕ) : ℝ :=
  if r ≤ s then kernel E r (s - r) x y else 0

/-- The independent killed path weight between absolute times. -/
noncomputable def killedTransition (E : Environment) {N : ℕ}
    (r s : ℕ) (x y : Config N) : ℝ :=
  if r ≤ s then killed E r (s - r) x y else 0

/-- Lemma 3.8, equation (230), for Bernoulli updates at every absolute time.
Includes the zero-length horizon and every particle number (even zero). -/
theorem lemma_3_8 (E : Environment) {N : ℕ} (r s : ℕ) (hrs : r ≤ s)
    (x y : Config N) (hx : InChamber x) (hy : InChamber y) :
    killedTransition E r s x y =
      Matrix.det (fun i j => transition E r s (x i) (y j)) := by
  simp only [killedTransition, transition, ite_eq_left hrs]
  exact killed_eq_det E r (s - r) x y hx hy

end Bernoulli
