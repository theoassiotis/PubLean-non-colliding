module

public import Bernoulli.PureBirthPaths
public import Bernoulli.MinorSemigroup

/-! The generator of minors is the independent pure-birth generator killed
on leaving the strict chamber. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped NNReal

namespace PureBirth

abbrev Chamber (N B : ℕ) := MinorSemigroup.Chamber N B

def natConfig {N B : ℕ} (x : Chamber N B) : Config N := fun i => (x.val i).val

theorem jump_monotone {N : ℕ} (x : Config N) (hx : StrictMono x) (k : Fin N) :
    Monotone (jump x k) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | rfl
  · have h := hx hij
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp_all [jump] <;> omega
  · exact le_rfl

/-- Weakly ordered repeated rows have zero determinant, so this also covers
the immediate collision produced by a single birth. -/
theorem det_delta_monotone {N : ℕ} (x y : Config N) (hx : Monotone x) (hy : StrictMono y) :
    (Matrix.of fun i j => delta (x i) (y j)).det = delta x y := by
  by_cases hs : StrictMono x
  · convert! Bernoulli.det_delta x y hs hy using 1
    · congr 1
      ext i j
      by_cases he : x i = y j <;> simp [delta, he]
    · by_cases he : x = y <;> simp [delta, he]
  · have hn : ¬ Function.Injective x := fun hi => hs (hx.strictMono_of_injective hi)
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i, j, he, hij⟩ := hn
    rw [Matrix.det_zero_of_row_eq hij (by funext k; simp [he])]
    have hxy : x ≠ y := by rintro rfl; exact hs hy
    simp [delta, hxy]

theorem scan_generator (E : Environment) {N : ℕ} (x y : Config N) :
    (jointClock E N : ℝ) * (scanStep E x y - delta x y) =
      ∑ i, E.rate (x i) * (delta (jump x i) y - delta x y) := by
  have hc : E.ceiling ≠ 0 := E.ceiling_pos.ne'
  have hN : (N + 1 : ℝ) ≠ 0 := by positivity
  have hi (i : Fin N) :
      (1 - E.rate (x i) * E.ceiling⁻¹) * delta x y +
        E.rate (x i) * E.ceiling⁻¹ * delta (jump x i) y =
      delta x y + E.rate (x i) * (delta (jump x i) y - delta x y) / E.ceiling := by ring
  simp only [scanStep, hi, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  change ((N + 1 : ℕ) : ℝ) * E.ceiling * _ = _
  push_cast
  field_simp
  ring

theorem generatorMatrix_delta (E : Environment) (B : ℕ) (i j : Fin B) :
    generatorMatrix E B i j = E.rate i.val *
      (delta (i.val + 1) j.val - delta i.val j.val) := by
  rw [generatorMatrix_apply]
  by_cases hij : i = j
  · subst j
    simp [delta]
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [hij, ↓reduceIte, delta, hval]
    by_cases hs : j.val = i.val + 1 <;> simp [hs, eq_comm]

noncomputable def chamberStep (E : Environment) (N B : ℕ) :
    Matrix (Chamber N B) (Chamber N B) ℝ :=
  fun x y => scanStep E (natConfig x) (natConfig y)

noncomputable def chamberGenerator (E : Environment) (N B : ℕ) :
    Matrix (Chamber N B) (Chamber N B) ℝ :=
  (jointClock E N : ℝ) • (chamberStep E N B - 1)

/-- The infinitesimal generator of the determinant semigroup is independently
the chamber restriction of the sequential birth generator. -/
theorem liftGenerator_eq_chamber (E : Environment) (N B : ℕ) :
    MinorSemigroup.liftGenerator N (generatorMatrix E B) = chamberGenerator E N B := by
  ext x y
  let a := natConfig x
  let b := natConfig y
  have ha : StrictMono a := x.property
  have hb : StrictMono b := y.property
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k j => delta (a k) (b j)
  have hbase : (1 : Matrix (Fin B) (Fin B) ℝ).submatrix x.val y.val = D := by
    ext k j
    simp [D, a, b, natConfig, delta, Matrix.one_apply, Fin.ext_iff]
  have hrow (i : Fin N) : (fun j => generatorMatrix E B (x.val i) (y.val j)) =
      E.rate (a i) • (fun j => delta (a i + 1) (b j)) + (-E.rate (a i)) • D i := by
    funext j
    rw [generatorMatrix_delta]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D, Matrix.of_apply, a, b, natConfig]
    ring
  have hup (i : Fin N) : D.updateRow i (fun j => delta (a i + 1) (b j)) =
      Matrix.of (fun k j => delta (jump a i k) (b j)) := by
    ext k j
    by_cases hk : k = i <;> simp [Matrix.updateRow, Function.update_apply, jump, hk, D]
  have heq : a = b ↔ x = y := by
    constructor
    · intro h
      apply Subtype.ext
      funext i
      exact Fin.ext (congrFun h i)
    · rintro rfl
      rfl
  change (∑ i, Matrix.det (Function.update _ i _)) = _
  simp only [hbase, hrow]
  change (∑ i, (D.updateRow i _).det) = _
  simp only [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
    hup, det_delta_monotone _ _ (jump_monotone a ha _) hb]
  have hD : D.det = delta a b := det_delta_monotone a b ha.monotone hb
  rw [hD]
  simp only [chamberGenerator, chamberStep, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  have hd : (if x = y then (1 : ℝ) else 0) = delta a b := by simp only [delta, heq]
  change (∑ i, (E.rate (a i) * delta (jump a i) b + -E.rate (a i) * delta a b)) =
    (jointClock E N : ℝ) * (scanStep E a b - (if x = y then 1 else 0))
  rw [hd, scan_generator]
  apply Finset.sum_congr rfl
  intro i _
  ring

end PureBirth
