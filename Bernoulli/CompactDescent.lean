module

public import Bernoulli.DescentCurve
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! Proposition 2.6, including compact sets lying entirely on either side. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Set

namespace Descent

/-- The existing one-sided nearest points, with empty sides omitted. -/
noncomputable def candidates (J : Set ℝ) (φ : ℝ) : Set ℝ :=
  (if (J ∩ Iic φ).Nonempty then {sSup (J ∩ Iic φ)} else ∅) ∪
  (if (J ∩ Ici φ).Nonempty then {sInf (J ∩ Ici φ)} else ∅)

theorem candidates_finite (J : Set ℝ) (φ : ℝ) : (candidates J φ).Finite := by
  unfold candidates
  split_ifs <;> simp

theorem candidates_subset {J : Set ℝ} (hJ : IsCompact J) (φ : ℝ) : candidates J φ ⊆ J := by
  intro x hx
  unfold candidates at hx
  rcases hx with hx | hx
  · by_cases h : (J ∩ Iic φ).Nonempty
    · simp only [h, ite_true, mem_singleton_iff] at hx
      subst x
      exact ((hJ.inter_right isClosed_Iic).sSup_mem h).1
    · simp only [h, ite_false, notMem_empty] at hx
  · by_cases h : (J ∩ Ici φ).Nonempty
    · simp only [h, ite_true, mem_singleton_iff] at hx
      subst x
      exact ((hJ.inter_right isClosed_Ici).sInf_mem h).1
    · simp only [h, ite_false, notMem_empty] at hx

theorem IsCurve.dominated_by_candidate {I : Set ℝ} {Ω : Set ℂ} {F : ℂ → ℂ}
    {Φ : ℝ → ℂ} {φ : ℝ} (D : IsCurve I Ω F Φ φ) (J : Set ℝ) (hJ : IsCompact J)
    (hJK : J ⊆ segment I Ω Φ φ) (x : ℝ) (hx : x ∈ J) :
    ∃ c ∈ candidates J φ, height F Φ x ≤ height F Φ c := by
  by_cases hleft : x ≤ φ
  · have hn : (J ∩ Iic φ).Nonempty := ⟨x, hx, hleft⟩
    have hcomp : IsCompact (J ∩ Iic φ) := hJ.inter_right isClosed_Iic
    have hc := hcomp.sSup_mem hn
    refine ⟨sSup (J ∩ Iic φ), ?_, ?_⟩
    · exact Or.inl (by simp only [hn, ite_true, mem_singleton_iff])
    · exact D.left_mono ⟨hJK hx, hleft⟩ ⟨hJK hc.1, hc.2⟩
        (le_csSup hcomp.bddAbove ⟨hx, hleft⟩)
  · have hright : φ ≤ x := (lt_of_not_ge hleft).le
    have hn : (J ∩ Ici φ).Nonempty := ⟨x, hx, hright⟩
    have hcomp : IsCompact (J ∩ Ici φ) := hJ.inter_right isClosed_Ici
    have hc := hcomp.sInf_mem hn
    refine ⟨sInf (J ∩ Ici φ), ?_, ?_⟩
    · exact Or.inr (by simp only [hn, ite_true, mem_singleton_iff])
    · exact D.right_anti ⟨hJK hc.1, hc.2⟩ ⟨hJK hx, hright⟩
        (csInf_le hcomp.bddBelow ⟨hx, hright⟩)

/-- Proposition 2.6 in a form that covers zero, one, or two distinct candidates.
The candidate set is nonempty, and the indicated supremum is an attained maximum. -/
theorem proposition_2_6 {I : Set ℝ} {Ω : Set ℂ} {F : ℂ → ℂ} {Φ : ℝ → ℂ} {φ : ℝ}
    (D : IsCurve I Ω F Φ φ) (J : Set ℝ) (hJ : IsCompact J) (hne : J.Nonempty)
    (hJK : J ⊆ segment I Ω Φ φ) :
    (candidates J φ).Nonempty ∧ (candidates J φ).Finite ∧ candidates J φ ⊆ J ∧
      IsGreatest (height F Φ '' J) (sSup (height F Φ '' candidates J φ)) ∧
      sSup (height F Φ '' J) = sSup (height F Φ '' candidates J φ) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, hc, _⟩ := D.dominated_by_candidate J hJ hJK x hx
  have hn : (candidates J φ).Nonempty := ⟨c, hc⟩
  have hf := candidates_finite J φ
  have hsub := candidates_subset hJ φ
  have hg := (hn.image (height F Φ)).isGreatest_csSup (hf.image (height F Φ))
  have hmax : IsGreatest (height F Φ '' J) (sSup (height F Φ '' candidates J φ)) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, heq⟩ := hg.1
      exact ⟨y, hsub hy, heq⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, ha, hya⟩ := D.dominated_by_candidate J hJ hJK y hy
      exact hya.trans (hg.2 ⟨a, ha, rfl⟩)
  exact ⟨hn, hf, hsub, hmax, hmax.csSup_eq⟩

/-- The paper's two-term maximum when both one-sided sets are nonempty. -/
theorem proposition_2_6_both {I : Set ℝ} {Ω : Set ℂ} {F : ℂ → ℂ} {Φ : ℝ → ℂ} {φ : ℝ}
    (D : IsCurve I Ω F Φ φ) (J : Set ℝ) (hJ : IsCompact J)
    (hJK : J ⊆ segment I Ω Φ φ) (hleft : (J ∩ Iic φ).Nonempty) (hright : (J ∩ Ici φ).Nonempty) :
    sSup (height F Φ '' J) =
      max (height F Φ (sSup (J ∩ Iic φ))) (height F Φ (sInf (J ∩ Ici φ))) := by
  rw [(proposition_2_6 D J hJ (hleft.mono inter_subset_left) hJK).2.2.2.2]
  have hc : candidates J φ = {sSup (J ∩ Iic φ), sInf (J ∩ Ici φ)} := by
    simp only [candidates, hleft, hright, ite_true, singleton_union]
  rw [hc, Set.image_pair]
  exact csSup_pair (height F Φ (sSup (J ∩ Iic φ))) (height F Φ (sInf (J ∩ Ici φ)))

theorem proposition_2_6_left_only {I : Set ℝ} {Ω : Set ℂ} {F : ℂ → ℂ} {Φ : ℝ → ℂ} {φ : ℝ}
    (D : IsCurve I Ω F Φ φ) (J : Set ℝ) (hJ : IsCompact J)
    (hJK : J ⊆ segment I Ω Φ φ) (hleft : (J ∩ Iic φ).Nonempty) (hright : ¬(J ∩ Ici φ).Nonempty) :
    sSup (height F Φ '' J) = height F Φ (sSup (J ∩ Iic φ)) := by
  rw [(proposition_2_6 D J hJ (hleft.mono inter_subset_left) hJK).2.2.2.2]
  have hc : candidates J φ = {sSup (J ∩ Iic φ)} := by simp [candidates, hleft, hright]
  rw [hc, image_singleton, csSup_singleton]

theorem proposition_2_6_right_only {I : Set ℝ} {Ω : Set ℂ} {F : ℂ → ℂ} {Φ : ℝ → ℂ} {φ : ℝ}
    (D : IsCurve I Ω F Φ φ) (J : Set ℝ) (hJ : IsCompact J)
    (hJK : J ⊆ segment I Ω Φ φ) (hleft : ¬(J ∩ Iic φ).Nonempty) (hright : (J ∩ Ici φ).Nonempty) :
    sSup (height F Φ '' J) = height F Φ (sInf (J ∩ Ici φ)) := by
  rw [(proposition_2_6 D J hJ (hright.mono inter_subset_left) hJK).2.2.2.2]
  have hc : candidates J φ = {sInf (J ∩ Ici φ)} := by simp [candidates, hleft, hright]
  rw [hc, image_singleton, csSup_singleton]

end Descent
