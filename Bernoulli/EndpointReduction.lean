module
public import Bernoulli.SpliceRegimes
public import Bernoulli.CompactDescent
public import Mathlib.Topology.Order.ExtrClosure

/-! Lemma 2.10: the two-sided endpoint reduction, including passage to the
identified compact endpoints for continuous envelopes. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology
namespace EndpointReduction

/-- The paper's parameter set for the complementary contour. -/
def longParams (U v : ℝ) : Set ℝ := {x | v ≤ |x| ∧ |x| ≤ U}
def shortTrace (Φ : ℝ → ℂ) (v : ℝ) : Set ℂ := Φ '' Icc (-v) v
def longTrace (Φ : ℝ → ℂ) (U v : ℝ) : Set ℂ := Φ '' longParams U v
noncomputable def endpointMax (F : ℂ → ℂ) (Φ : ℝ → ℂ) (v : ℝ) : ℝ :=
  max (Descent.height F Φ (-v)) (Descent.height F Φ v)

theorem longParams_eq (U v : ℝ) (hv : 0 ≤ v) :
    longParams U v = Icc (-U) (-v) ∪ Icc v U := by
  ext x
  simp only [longParams, mem_ofPred, mem_union, mem_Icc, abs_le]
  constructor
  · rintro ⟨hlo, h₁, h₂⟩
    rcases le_total x 0 with hx | hx
    · left
      rw [abs_of_nonpos hx] at hlo
      constructor <;> linarith
    · right
      rw [abs_of_nonneg hx] at hlo
      exact ⟨hlo, h₂⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · have hx : x ≤ 0 := by linarith
      rw [abs_of_nonpos hx]
      exact ⟨by linarith, h₁, by linarith⟩
    · have hx : 0 ≤ x := by linarith
      rw [abs_of_nonneg hx]
      exact ⟨h₁, by linarith, h₂⟩

theorem longParams_compact (U v : ℝ) (hv : 0 ≤ v) : IsCompact (longParams U v) := by
  rw [longParams_eq U v hv]
  exact isCompact_Icc.union isCompact_Icc

/-- The real-phase bound at every interior permitted parameter. -/
theorem interior_bound {U v : ℝ} {Ω : Set ℂ} {F : ℂ → ℂ} {Φ : ℝ → ℂ}
    (D : Descent.IsCurve (Ico (-U) U) Ω F Φ 0)
    (hsegment : Ioo (-U) U ⊆ Descent.segment (Ico (-U) U) Ω Φ 0)
    (hv : 0 < v) (hvU : v < U) (x : ℝ) (hx : x ∈ Ioo (-U) U)
    (hcut : v ≤ |x|) : Descent.height F Φ x ≤ endpointMax F Φ v := by
  have hn : -v ∈ Descent.segment (Ico (-U) U) Ω Φ 0 := hsegment ⟨by linarith, by linarith⟩
  have hp : v ∈ Descent.segment (Ico (-U) U) Ω Φ 0 := hsegment ⟨by linarith, hvU⟩
  by_cases hxneg : x ≤ 0
  · have horder : x ≤ -v := by rw [abs_of_nonpos hxneg] at hcut; linarith
    exact (D.left_mono ⟨hsegment hx, hxneg⟩ ⟨hn, neg_nonpos.mpr hv.le⟩ horder).trans (le_max_left _ _)
  · have hxpos : 0 ≤ x := (lt_of_not_ge hxneg).le
    have horder : v ≤ x := by simpa only [abs_of_nonneg hxpos] using hcut
    exact (D.right_anti ⟨hp, hv.le⟩ ⟨hsegment hx, hxpos⟩ horder).trans (le_max_right _ _)

/-- Continuity extends a bound on the two open outward intervals to the full
closed complementary parameter set, including both identified endpoints. -/
theorem closed_bound (g : ℝ → ℝ) (U v M : ℝ) (hv : 0 < v) (hvU : v < U)
    (hg : ContinuousOn g (Icc (-U) U))
    (hb : ∀ x ∈ Ioo (-U) U, v ≤ |x| → g x ≤ M) :
    ∀ x ∈ longParams U v, g x ≤ M := by
  have hleft : ∀ x ∈ Icc (-U) (-v), g x ≤ M := by
    intro x hx
    apply ContinuousWithinAt.closure_le (s := Ioo (-U) (-v))
      (by rw [closure_Ioo (ne_of_lt (by linarith : -U < -v))]; exact hx)
      ((hg x ⟨hx.1, by linarith [hx.2]⟩).mono (fun y hy => ⟨hy.1.le, by linarith [hy.2]⟩))
      continuousWithinAt_const
    intro y hy
    apply hb y ⟨hy.1, by linarith [hy.2]⟩
    rw [abs_of_neg (by linarith [hy.2] : y < 0)]
    linarith [hy.2]
  have hright : ∀ x ∈ Icc v U, g x ≤ M := by
    intro x hx
    apply ContinuousWithinAt.closure_le (s := Ioo v U)
      (by rw [closure_Ioo hvU.ne]; exact hx)
      ((hg x ⟨by linarith [hx.1], hx.2⟩).mono (fun y hy => ⟨by linarith [hy.1], hy.2.le⟩))
      continuousWithinAt_const
    intro y hy
    apply hb y ⟨by linarith [hy.1], hy.2⟩
    rw [abs_of_pos (by linarith [hy.1] : 0 < y)]
    exact hy.1.le
  intro x hx
  rw [longParams_eq U v hv.le] at hx
  exact hx.elim (hleft x) (hright x)

/-- A continuous envelope agreeing with exp(Re F) away from the compact
endpoints has the full closed-contour bound, even when its endpoint value is zero. -/
theorem envelope_bound {U v : ℝ} {Ω : Set ℂ} {F : ℂ → ℂ} {Φ : ℝ → ℂ}
    (D : Descent.IsCurve (Ico (-U) U) Ω F Φ 0)
    (hsegment : Ioo (-U) U ⊆ Descent.segment (Ico (-U) U) Ω Φ 0)
    (hv : 0 < v) (hvU : v < U) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc (-U) U))
    (heq : ∀ x ∈ Ioo (-U) U, g x = Real.exp (Descent.height F Φ x)) :
    ∀ x ∈ longParams U v, g x ≤ Real.exp (endpointMax F Φ v) := by
  apply closed_bound g U v _ hv hvU hg
  intro x hx hcut
  rw [heq x hx]
  exact Real.exp_le_exp.mpr (interior_bound D hsegment hv hvU x hx hcut)

/-- The displayed bound is an attained maximum, rather than only a supremum. -/
theorem greatest_of_bound {β : Type} [LinearOrder β] (Φ : ℝ → ℂ) (h : ℂ → β) (U v : ℝ) (hv : 0 ≤ v) (hvU : v ≤ U)
    (hb : ∀ z ∈ longTrace Φ U v, h z ≤ max (h (Φ (-v))) (h (Φ v))) :
    IsGreatest (h '' longTrace Φ U v) (max (h (Φ (-v))) (h (Φ v))) := by
  have hn : Φ (-v) ∈ longTrace Φ U v := ⟨-v, by simp only [longParams, mem_ofPred, abs_neg, abs_of_nonneg hv]; exact ⟨le_rfl, hvU⟩, rfl⟩
  have hp : Φ v ∈ longTrace Φ U v := ⟨v, by simp only [longParams, mem_ofPred, abs_of_nonneg hv]; exact ⟨le_rfl, hvU⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rcases le_total (h (Φ (-v))) (h (Φ v)) with hh | hh
    · rw [max_eq_right hh]
      exact mem_image_of_mem h hp
    · rw [max_eq_left hh]
      exact mem_image_of_mem h hn
  · rintro y ⟨z, hz, rfl⟩
    exact hb z hz

end EndpointReduction
