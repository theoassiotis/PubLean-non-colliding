module

public import Bernoulli.PathProbability
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Iterating unbounded complex eigenfunctions with proved absolute convergence. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedPaths

open Bernoulli (History)

noncomputable def observable {S : Type} (W : ℕ → S → S → ℝ) (f : S → ℂ)
    {n : ℕ} (r : ℕ) (x : S) (p : History S n) : ℂ :=
  (weight W id r x p : ℂ) * f (endpoint id x p)

theorem observable_succ {S : Type} (W : ℕ → S → S → ℝ) (f : S → ℂ)
    {n : ℕ} (r : ℕ) (x z : S) (p : History S n) :
    observable W f (n := n + 1) r x (z, p) = (W r x z : ℂ) * observable W f (r + 1) z p := by
  simp only [observable, weight, endpoint, id_eq, Complex.ofReal_mul, mul_assoc]

noncomputable def growth (C : ℕ → ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => growth C (r + 1) n * C r

theorem growth_nonneg (C : ℕ → ℝ) (hC : ∀ r, 0 ≤ C r) (r n : ℕ) : 0 ≤ growth C r n := by
  induction n generalizing r with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (ih (r + 1)) (hC r)

/-- A uniform one-step absolute-moment bound propagates over every finite horizon. -/
theorem observable_summable_bound {S : Type} (W : ℕ → S → S → ℝ) (f : S → ℂ)
    (C : ℕ → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hrow : ∀ r x, Summable (fun z => ‖(W r x z : ℂ) * f z‖))
    (hbound : ∀ r x, (∑' z, ‖(W r x z : ℂ) * f z‖) ≤ C r * ‖f x‖)
    (r n : ℕ) (x : S) :
    Summable (fun p : History S n => ‖observable W f r x p‖) ∧
      (∑' p : History S n, ‖observable W f r x p‖) ≤ growth C r n * ‖f x‖ := by
  induction n generalizing r x with
  | zero =>
    constructor
    · exact (hasSum_fintype _).summable
    · simp [observable, weight, endpoint, growth]
  | succ n ih =>
    let G := growth C (r + 1) n
    have hG : 0 ≤ G := growth_nonneg C hC (r + 1) n
    have hfiber (z : S) : Summable (fun p : History S n => ‖observable W f (n := n + 1) r x (z, p)‖) := by
      simp only [observable_succ, norm_mul]
      exact (ih (r + 1) z).1.mul_left ‖(W r x z : ℂ)‖
    have hfiberBound (z : S) :
        (∑' p : History S n, ‖observable W f (n := n + 1) r x (z, p)‖) ≤ G * ‖(W r x z : ℂ) * f z‖ := by
      simp only [observable_succ, norm_mul, tsum_mul_left]
      calc
        _ ≤ ‖(W r x z : ℂ)‖ * (G * ‖f z‖) :=
          mul_le_mul_of_nonneg_left (ih (r + 1) z).2 (norm_nonneg _)
        _ = _ := by ring
    have houter : Summable (fun z => ∑' p : History S n, ‖observable W f (n := n + 1) r x (z, p)‖) :=
      Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
        hfiberBound ((hrow r x).mul_left G)
    have hsum : Summable (fun p : S × History S n => ‖observable W f (n := n + 1) r x p‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hfiber, houter⟩
    refine ⟨hsum, ?_⟩
    change (∑' p : S × History S n, ‖observable W f (n := n + 1) r x p‖) ≤ _
    rw [hsum.tsum_prod]
    calc
      _ ≤ ∑' z, G * ‖(W r x z : ℂ) * f z‖ :=
        Summable.tsum_le_tsum hfiberBound houter ((hrow r x).mul_left G)
      _ = G * ∑' z, ‖(W r x z : ℂ) * f z‖ := tsum_mul_left
      _ ≤ G * (C r * ‖f x‖) := mul_le_mul_of_nonneg_left (hbound r x) hG
      _ = growth C r (n + 1) * ‖f x‖ := by simp only [growth, G]; ring

/-- Iteration of a one-step eigenfunction, including all integrability obligations. -/
theorem observable_hasSum {S : Type} (W : ℕ → S → S → ℝ) (f : S → ℂ)
    (m : ℕ → ℂ) (C : ℕ → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hrow : ∀ r x, Summable (fun z => ‖(W r x z : ℂ) * f z‖))
    (hbound : ∀ r x, (∑' z, ‖(W r x z : ℂ) * f z‖) ≤ C r * ‖f x‖)
    (heigen : ∀ r x, HasSum (fun z => (W r x z : ℂ) * f z) (f x * m r))
    (r n : ℕ) (x : S) :
    HasSum (fun p : History S n => observable W f r x p)
      (f x * ∏ k ∈ Finset.range n, m (r + k)) := by
  induction n generalizing r x with
  | zero => simp [observable, weight, endpoint]
  | succ n ih =>
    have hs : Summable (fun p : S × History S n => observable W f (n := n + 1) r x p) :=
      (observable_summable_bound W f C hC hrow hbound r (n + 1) x).1.of_norm
    apply hs.hasSum_iff.mpr
    rw [hs.tsum_prod]
    have hfiber (z : S) : (∑' p : History S n, observable W f (n := n + 1) r x (z, p)) =
        ((W r x z : ℂ) * f z) * ∏ k ∈ Finset.range n, m ((r + 1) + k) := by
      simp only [observable_succ, tsum_mul_left, (ih (r + 1) z).tsum_eq, mul_assoc]
    simp only [hfiber, tsum_mul_right, (heigen r x).tsum_eq]
    rw [Finset.prod_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    ring

/-- With no survival restriction every history survives. -/
theorem survives_true {S : Type} {n : ℕ} (r : ℕ) (x : S) (p : History S n) :
    Survives (fun _ => True) (fun _ _ _ => True) id r x p := by
  induction n generalizing r x with
  | zero => trivial
  | succ n ih => obtain ⟨z, p⟩ := p; exact ⟨trivial, ih (r + 1) z p⟩

/-- Summing one endpoint fiber gives the same transition kernel, times the observable. -/
theorem observable_fiber {S : Type} (W : ℕ → S → S → ℝ) (f : S → ℂ)
    (r n : ℕ) (x y : S) :
    (∑' p : (endpoint id x : History S n → S) ⁻¹' {y}, observable W f r x p.val) =
      (full W (fun _ => True) (fun _ _ _ => True) r n x y : ℂ) * f y := by
  rw [tsum_subtype]
  have heq (p : History S n) :
      ((endpoint id x : History S n → S) ⁻¹' {y}).indicator (fun p => observable W f r x p) p =
      (term W (fun _ => True) (fun _ _ _ => True) id r x y p : ℂ) * f y := by
    by_cases h : endpoint id x p = y
    · simp [Set.indicator, observable, term, h, survives_true r x p]
    · simp [Set.indicator, term, h]
  simp only [heq, tsum_mul_right, ← Complex.ofReal_tsum]
  rfl

/-- The absolute moment on an endpoint fiber is the kernel weight times its norm. -/
theorem observable_norm_fiber {S : Type} (W : ℕ → S → S → ℝ)
    (hW : ∀ r x z, 0 ≤ W r x z) (f : S → ℂ) (r n : ℕ) (x y : S) :
    (∑' p : (endpoint id x : History S n → S) ⁻¹' {y}, ‖observable W f r x p.val‖) =
      full W (fun _ => True) (fun _ _ _ => True) r n x y * ‖f y‖ := by
  rw [tsum_subtype ((endpoint id x : History S n → S) ⁻¹' {y})
    (fun p : History S n => ‖observable W f r x p‖)]
  have heq (p : History S n) :
      ((endpoint id x : History S n → S) ⁻¹' {y}).indicator (fun p => ‖observable W f r x p‖) p =
      term W (fun _ => True) (fun _ _ _ => True) id r x y p * ‖f y‖ := by
    by_cases h : endpoint id x p = y
    · simp [Set.indicator, observable, term, h, survives_true r x p,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg W hW id r x p)]
    · simp [Set.indicator, term, h]
  simp only [heq, tsum_mul_right]
  rfl

end WeightedPaths
