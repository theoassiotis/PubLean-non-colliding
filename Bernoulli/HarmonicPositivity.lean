module

public import Bernoulli.CharacteristicPolynomial
public import Mathlib.Data.Fintype.Pi

/-! A positive interlacing expansion proves Lemma 3.7 for arbitrary positive
rates. No spatial bounds or asymptotic hypotheses are needed. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Inhomogeneous

theorem determinant_row_differences {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hcol : ∀ i, A i 0 = 1) :
    A.det = (Matrix.of fun i j : Fin N => A i.succ j.succ - A i.castSucc j.succ).det := by
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    fun i => Fin.cases (A 0) (fun k j => A k.succ j - A k.castSucc j) i
  calc
    A.det = B.det := Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      (fun _ => rfl) (fun i j => by simp [B])
    _ = (B.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp [B, hcol]
    _ = _ := rfl

theorem positivePolynomial_coeff_difference (rate : ℕ → ℝ) (a b j : ℕ) (hab : a ≤ b) :
    (positivePolynomial rate b).coeff (j + 1) - (positivePolynomial rate a).coeff (j + 1) =
      ∑ k ∈ Finset.Ico a b, (rate k)⁻¹ * (positivePolynomial rate k).coeff j := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [positivePolynomial_coeff_succ, Finset.sum_Ico_succ_top hab]
    rw [← ih]
    ring

def interlacingIntervals {N : ℕ} (x : Fin (N + 1) → ℕ) (i : Fin N) : Finset ℕ :=
  Finset.Ico (x i.castSucc) (x i.succ)

theorem interlacing_strictMono {N : ℕ} (x : Fin (N + 1) → ℕ) (hx : StrictMono x)
    (y : Fin N → ℕ) (hy : y ∈ Fintype.piFinset (interlacingIntervals x)) : StrictMono y := by
  have hs : ∀ i, x i.castSucc ≤ y i ∧ y i < x i.succ := by
    simpa only [Fintype.mem_piFinset, interlacingIntervals, Finset.mem_Ico] using hy
  intro i j hij
  have hij' : i.succ ≤ j.castSucc := by exact_mod_cast (Nat.succ_le_of_lt hij)
  exact (hs i).2.trans_le ((hx.monotone hij').trans (hs j).1)

/-- A finite sum over interlacing rows. Every weight is positive when rates are. -/
theorem h_interlacing {N : ℕ} (rate : ℕ → ℝ) (x : Fin (N + 1) → ℕ) (hx : StrictMono x) :
    h rate x = ∑ y ∈ Fintype.piFinset (interlacingIntervals x),
      (∏ i, (rate (y i))⁻¹) * h rate y := by
  rw [h, determinant_row_differences _ (fun i => positivePolynomial_coeff_zero rate (x i))]
  simp only [Matrix.of_apply]
  let D := (Matrix.detRowAlternating : (Fin N → ℝ) [⋀^Fin N]→ₗ[ℝ] ℝ).toMultilinearMap
  have he : (Matrix.of fun i j : Fin N =>
      (positivePolynomial rate (x i.succ)).coeff j.succ.val -
        (positivePolynomial rate (x i.castSucc)).coeff j.succ.val) =
      (fun i => ∑ k ∈ interlacingIntervals x i,
        (rate k)⁻¹ • (fun j : Fin N => (positivePolynomial rate k).coeff j.val)) := by
    ext i j
    simp only [Matrix.of_apply, Fin.val_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact positivePolynomial_coeff_difference rate _ _ _
      (hx.monotone (Fin.castSucc_le_succ i))
  rw [he]
  change D (fun i => ∑ k ∈ interlacingIntervals x i,
    (rate k)⁻¹ • (fun j : Fin N => (positivePolynomial rate k).coeff j.val)) = _
  rw [D.map_sum_finset]
  apply Finset.sum_congr rfl
  intro y _
  exact D.map_smul_univ (fun i => (rate (y i))⁻¹)
    (fun i j => (positivePolynomial rate (y i)).coeff j.val)

/-- Lemma 3.7: h_N is strictly positive throughout the strict Weyl chamber. -/
theorem h_pos (rate : ℕ → ℝ) (hrate : ∀ k, 0 < rate k) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) : 0 < h rate x := by
  induction N with
  | zero => simp [h]
  | succ N ih =>
    rw [h_interlacing rate x hx]
    apply Finset.sum_pos
    · intro y hy
      exact mul_pos (Finset.prod_pos (fun i _ => inv_pos.mpr (hrate (y i))))
        (ih y (interlacing_strictMono x hx y hy))
    · refine ⟨(fun i => x i.castSucc), ?_⟩
      simp only [Fintype.mem_piFinset, interlacingIntervals, Finset.mem_Ico]
      intro i
      exact ⟨le_rfl, hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ)⟩

end Inhomogeneous
