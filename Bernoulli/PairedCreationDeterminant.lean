module
public import Bernoulli.GaussianParityBasis

/-! Divided exterior pair powers as ordinary determinants. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Operator
namespace GaussianVandermonde

def interleave {N m : ℕ} (u v : Fin m → Space N) (k : Fin (2 * m)) : Space N :=
  if k.val % 2 = 0 then u ⟨k.val / 2, by have := k.isLt; omega⟩
  else v ⟨k.val / 2, by have := k.isLt; omega⟩

theorem interleave_even {N m : ℕ} (u v : Fin m → Space N) (i : Fin m) :
    interleave u v ⟨2 * i.val, by omega⟩ = u i := by simp [interleave]

theorem interleave_odd {N m : ℕ} (u v : Fin m → Space N) (i : Fin m) :
    interleave u v ⟨2 * i.val + 1, by omega⟩ = v i := by
  simp [interleave]
  congr
  omega

theorem creation_interleave_product {N m : ℕ} (u v : Fin m → Space N) :
    (List.ofFn fun k => creation N (interleave u v k)).prod =
      (List.ofFn fun i => creation N (u i) * creation N (v i)).prod := by
  rw [List.ofFn_mul', List.prod_flatten, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  simp only [List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.zero_add]
  simp only [Function.comp_apply, List.prod_cons, List.prod_nil, mul_one]
  rw [interleave_even, interleave_odd]

theorem paired_creation_det_even {m : ℕ} (u v : Fin m → Space (2 * m)) :
    volumeCLM (2 * m) ((m.factorial : ℝ)⁻¹ •
      (∑ i, creation (2 * m) (u i) * creation (2 * m) (v i)) ^ m) =
      (Matrix.of fun i j => interleave u v i j).det := by
  rw [creation_pair_divided_power, ← creation_interleave_product, volumeCLM_creation_product]

theorem paired_creation_det_odd {m : ℕ} (u v : Fin m → Space (2 * m + 1))
    (w : Space (2 * m + 1)) :
    volumeCLM (2 * m + 1) (((m.factorial : ℝ)⁻¹ •
      (∑ i, creation (2 * m + 1) (u i) * creation (2 * m + 1) (v i)) ^ m) *
      creation (2 * m + 1) w) =
      (Matrix.of fun i j : Fin (2 * m + 1) =>
        (Fin.snoc (interleave u v) w : Fin (2 * m + 1) → Space (2 * m + 1)) i j).det := by
  rw [creation_pair_divided_power]
  have hw : (List.ofFn fun i : Fin (2 * m + 1) => creation (2 * m + 1)
      ((Fin.snoc (interleave u v) w : Fin (2 * m + 1) → Space (2 * m + 1)) i)).prod =
      (List.ofFn fun i => creation (2 * m + 1) (u i) * creation (2 * m + 1) (v i)).prod *
        creation (2 * m + 1) w := by
    rw [List.ofFn_succ', List.prod_concat]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [creation_interleave_product]
  rw [← hw, volumeCLM_creation_product]

end GaussianVandermonde
