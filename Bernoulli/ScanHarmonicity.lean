module

public import Bernoulli.HarmonicGenerator
public import Bernoulli.HarmonicPathSum

/-! Harmonicity of the independently killed sequential scan used in the
continuous-time construction. Collision jumps contribute zero determinant. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous
open scoped ENNReal

namespace CollisionTail

theorem h_zero_of_not_injective (rate : ℕ → ℝ) {N : ℕ} (x : Fin N → ℕ)
    (hx : ¬ Function.Injective x) : h rate x = 0 := by
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨i, j, he, hij⟩ := hx
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp [he]

noncomputable def chamberH (rate : ℕ → ℝ) {N : ℕ} (x : Fin N → ℕ) : ℝ :=
  if StrictMono x then h rate x else 0

theorem chamberH_nonneg (rate : ℕ → ℝ) (hr : ∀ k, 0 < rate k) {N : ℕ} (x : Fin N → ℕ) :
    0 ≤ chamberH rate x := by
  unfold chamberH
  split_ifs with hx
  · exact (h_pos rate hr x hx).le
  · exact le_refl 0

theorem chamberH_jump (rate : ℕ → ℝ) {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) (i : Fin N) :
    chamberH rate (PureBirth.jump x i) = h rate (PureBirth.jump x i) := by
  unfold chamberH
  split_ifs with hy
  · rfl
  · have hn : ¬ Function.Injective (PureBirth.jump x i) :=
      fun hi => hy ((PureBirth.jump_monotone x hx i).strictMono_of_injective hi)
    exact (h_zero_of_not_injective rate _ hn).symm

theorem scanStep_chamberH_hasSum (E : PureBirth.Environment) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) :
    HasSum (fun y => PureBirth.scanStep E x y * chamberH E.rate y) (h E.rate x) := by
  have hd (z : Fin N → ℕ) : HasSum (fun y => PureBirth.delta z y * chamberH E.rate y) (chamberH E.rate z) := by
    convert! hasSum_ite_eq z (chamberH E.rate z) using 1
    funext y
    by_cases hy : y = z
    · subst y; simp [PureBirth.delta]
    · simp [PureBirth.delta, hy, Ne.symm hy]
  have hi (i : Fin N) := ((hd x).mul_left (1 - E.rate (x i) * E.ceiling⁻¹)).add
    ((hd (PureBirth.jump x i)).mul_left (E.rate (x i) * E.ceiling⁻¹))
  have hs := ((hd x).add (hasSum_sum (s := Finset.univ) (fun i _ => hi i))).div_const (N + 1 : ℕ)
  have hxx : chamberH E.rate x = h E.rate x := by simp [chamberH, hx]
  have hv : (chamberH E.rate x + ∑ i : Fin N,
      ((1 - E.rate (x i) * E.ceiling⁻¹) * chamberH E.rate x +
        (E.rate (x i) * E.ceiling⁻¹) * chamberH E.rate (PureBirth.jump x i))) / (N + 1 : ℕ) = h E.rate x := by
    simp only [hxx, chamberH_jump E.rate x hx]
    have he (i : Fin N) :
        (1 - E.rate (x i) * E.ceiling⁻¹) * h E.rate x +
          (E.rate (x i) * E.ceiling⁻¹) * h E.rate (PureBirth.jump x i) =
        h E.rate x + E.ceiling⁻¹ * (E.rate (x i) * (h E.rate (PureBirth.jump x i) - h E.rate x)) := by ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_birth_generator_zero E.rate E.rate_pos]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero,
      Nat.cast_add, Nat.cast_one]
    have hn : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hv] at hs
  convert! hs using 1
  funext y
  unfold PureBirth.scanStep
  rw [div_mul_eq_mul_div, add_mul, Finset.sum_mul]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem scan_harmonic_row_ennreal (E : PureBirth.Environment) {N : ℕ} (x : Fin N → ℕ) :
    (∑' y, if StrictMono x ∧ StrictMono y then
      ENNReal.ofReal (PureBirth.scanStep E x y) * ENNReal.ofReal (h E.rate y) else 0) =
      if StrictMono x then ENNReal.ofReal (h E.rate x) else 0 := by
  by_cases hx : StrictMono x
  · rw [ite_eq_left hx]
    have hs := scanStep_chamberH_hasSum E x hx
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg
      (PureBirth.scanStep_nonneg E x y) (chamberH_nonneg E.rate E.rate_pos y)) hs.summable]
    apply tsum_congr
    intro y
    by_cases hy : StrictMono y <;>
      simp only [hx, hy, true_and, ite_true, ite_false, and_false, chamberH,
        ENNReal.ofReal_mul (PureBirth.scanStep_nonneg E x y), mul_zero, ENNReal.ofReal_zero]
  · simp [hx]

theorem scan_harmonic_endpoint_total (E : PureBirth.Environment) {N : ℕ} (r n : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) :
    (∑' y, (∑' p : Bernoulli.History (Fin N → ℕ) n,
      ENNReal.ofReal (WeightedPaths.term (fun _ => PureBirth.scanStep E) StrictMono
        (fun _ z y => StrictMono z ∧ StrictMono y) id r x y p)) * ENNReal.ofReal (h E.rate y)) =
      ENNReal.ofReal (h E.rate x) := by
  simpa only [hx, ite_true] using WeightedPaths.harmonic_endpoint_total
    (fun _ => PureBirth.scanStep E) (fun _ => PureBirth.scanStep_nonneg E)
    StrictMono (fun _ z y => StrictMono z ∧ StrictMono y) (fun y => ENNReal.ofReal (h E.rate y))
    (fun _ _ _ h => h.2) (fun _ z => by
      by_cases hz : StrictMono z <;>
        simpa only [hz, ite_true, ite_false] using! scan_harmonic_row_ennreal E z) r n x

end CollisionTail
