module

public import Bernoulli.CurveIntegral
public import Bernoulli.ContourPoles

/-! Winding normalization and rational integrals for closed piecewise C1 contours. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Set

namespace Contour

/-- The usual analytic winding index. It is defined by the actual parametrized
line integral, independently of any transition kernel. -/
noncomputable def ClosedCurve.windingIndex (Γ : ClosedCurve) (a : ℂ) : ℂ :=
  Γ.integral (fun z => (z - a)⁻¹) / (2 * Real.pi * I)

theorem two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem ClosedCurve.integral_sub_inv (Γ : ClosedCurve) (a : ℂ)
    (ha : Γ.windingIndex a = 1) :
    Γ.integral (fun z => (z - a)⁻¹) = 2 * Real.pi * I :=
  (div_eq_one_iff_eq two_pi_I_ne_zero).mp ha

theorem ClosedCurve.integral_sub_zpow (Γ : ClosedCurve) (a : ℂ) (n : ℤ)
    (hn : n ≠ -1) (ha : a ∉ Γ.trace) :
    Γ.integral (fun z => (z - a) ^ n) = 0 := by
  apply Γ.integral_eq_zero_of_primitive _ (fun z => (z - a) ^ (n + 1) / (n + 1))
  · exact (continuousOn_id.sub continuousOn_const).zpow₀ n
      (fun z hz => Or.inl (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz ha)))
  · intro z hz
    have hza : z - a ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz ha)
    convert! ((hasDerivAt_zpow (n + 1) (z - a) (Or.inl hza)).comp z
      ((hasDerivAt_id z).sub_const a)).div_const (n + 1 : ℂ) using 1
    have hn' : (n + 1 : ℂ) ≠ 0 := by
      rwa [Ne, ← eq_neg_iff_add_eq_zero, ← Int.cast_one, ← Int.cast_neg, Int.cast_inj]
    simp [mul_div_cancel_left₀ _ hn']

theorem ClosedCurve.poleProduct_continuousOn (Γ : ClosedCurve) (l : List ℂ)
    (hl : ∀ a ∈ l, a ∉ Γ.trace) : ContinuousOn (poleProduct l) Γ.trace := by
  induction l with
  | nil => exact continuousOn_const
  | cons a l ih =>
    apply ContinuousOn.mul _ (ih fun b hb => hl b (by simp [hb]))
    exact (continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (hl a (by simp))))

/-- Proper rational products have the same integral on every winding-one contour,
including lists containing repeated poles. -/
theorem ClosedCurve.integral_poleProduct (Γ : ClosedCurve) (l : List ℂ)
    (hl : ∀ a ∈ l, a ∉ Γ.trace) (hwind : ∀ a ∈ l, Γ.windingIndex a = 1) :
    Γ.integral (poleProduct l) = if l.length = 1 then 2 * Real.pi * I else 0 := by
  classical
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rw [← hn]
    cases l with
    | nil =>
      simp only [List.length_nil, Nat.zero_ne_one, ite_false]
      apply Γ.integral_eq_zero_of_primitive _ id continuousOn_const
      intro z _
      exact hasDerivAt_id z
    | cons a l =>
      have ha : a ∉ Γ.trace := hl a (by simp)
      by_cases hall : ∀ b ∈ a :: l, b = a
      · have heq := List.eq_replicate_length.mpr hall
        rw [heq]
        change Γ.integral (fun z => poleProduct (List.replicate (a :: l).length a) z) = _
        simp only [poleProduct, List.map_replicate, List.prod_replicate, List.length_replicate]
        by_cases hone : (a :: l).length = 1
        · simp only [hone, pow_one, ite_true]
          exact Γ.integral_sub_inv a (hwind a (by simp))
        · rw [ite_eq_right hone]
          have hexp : -((a :: l).length : ℤ) ≠ -1 := by omega
          convert Γ.integral_sub_zpow a _ hexp ha using 2
          funext z
          simp only [zpow_neg, zpow_natCast, inv_pow]
      · push Not at hall
        obtain ⟨b, hb, hba⟩ := hall
        have hbl : b ∈ l := by simpa only [List.mem_cons, hba, false_or] using hb
        let q := l.erase b
        have hperm : l.Perm (b :: q) := List.perm_cons_erase hbl
        have hq : ∀ d ∈ q, d ∉ Γ.trace := fun d hd =>
          hl d (List.mem_cons_of_mem a (List.mem_of_mem_erase hd))
        have hwq : ∀ d ∈ q, Γ.windingIndex d = 1 := fun d hd =>
          hwind d (List.mem_cons_of_mem a (List.mem_of_mem_erase hd))
        have hA : ∀ d ∈ a :: q, d ∉ Γ.trace := by simpa using And.intro ha hq
        have hB : ∀ d ∈ b :: q, d ∉ Γ.trace := by simpa using And.intro (hl b hb) hq
        have hwA : ∀ d ∈ a :: q, Γ.windingIndex d = 1 := by
          simpa using And.intro (hwind a (by simp)) hwq
        have hwB : ∀ d ∈ b :: q, Γ.windingIndex d = 1 := by
          simpa using And.intro (hwind b hb) hwq
        have hlen : (a :: q).length = l.length := by
          dsimp [q]; simp only [List.length_erase_of_mem hbl]
          have := List.length_pos_of_mem hbl
          omega
        have hlenB : (b :: q).length = (a :: q).length := rfl
        have hlt : (a :: q).length < n := by simp only [List.length_cons] at hn; omega
        have hIA := ih _ hlt (a :: q) hA hwA rfl
        have hIB := ih _ (hlenB.trans_lt hlt) (b :: q) hB hwB rfl
        calc
          Γ.integral (poleProduct (a :: l)) =
              Γ.integral (fun z => (a - b)⁻¹ *
                (poleProduct (a :: q) z - poleProduct (b :: q) z)) := by
            apply Γ.integral_congr
            intro z hz
            have hza : z - a ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz ha)
            have hzb : z - b ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (hl b hb))
            have hab : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hba)
            simp only [poleProduct_cons]
            have hp : poleProduct l z = (z - b)⁻¹ * poleProduct q z :=
              (hperm.map (fun d => (z - d)⁻¹)).prod_eq
            rw [hp]
            field_simp
            ring
          _ = (a - b)⁻¹ * (Γ.integral (poleProduct (a :: q)) -
                Γ.integral (poleProduct (b :: q))) := by
            rw [Γ.integral_const_mul, Γ.integral_sub _ _
              (Γ.poleProduct_continuousOn _ hA) (Γ.poleProduct_continuousOn _ hB)]
          _ = if (a :: l).length = 1 then 2 * Real.pi * I else 0 := by
            rw [hIA, hIB, hlenB, sub_self, mul_zero]
            have : (a :: l).length ≠ 1 := by
              simp only [List.length_cons]; have := List.length_pos_of_mem hbl; omega
            rw [ite_eq_right this]

end Contour
