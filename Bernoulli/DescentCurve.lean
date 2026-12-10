module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! Definition 2.5 and monotonicity on the descent segment, retaining countably
many exceptional parameters and local absolute continuity. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace Descent

noncomputable def segment (I : Set ℝ) (Ω : Set ℂ) (Φ : ℝ → ℂ) (φ : ℝ) : Set ℝ :=
  connectedComponentIn (I ∩ Φ ⁻¹' Ω) φ

noncomputable def height (F : ℂ → ℂ) (Φ : ℝ → ℂ) (θ : ℝ) : ℝ := (F (Φ θ)).re

/-- Local absolute continuity on an interval, expressed on each compact
subinterval. This includes one-sided continuity at any included endpoint. -/
def LocallyAC (g : ℝ → ℝ) (K : Set ℝ) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, AbsolutelyContinuousOnInterval g a b

/-- Definition 2.5. The base point in the plane is Φ φ. The connected component
is computed in the actual permitted parameter set I ∩ Φ⁻¹(Ω). -/
structure IsCurve (I : Set ℝ) (Ω : Set ℂ) (F : ℂ → ℂ) (Φ : ℝ → ℂ) (φ : ℝ) : Prop where
  interval : I.OrdConnected
  continuous : ContinuousOn Φ I
  injective : InjOn Φ I
  base : φ ∈ I ∩ Φ ⁻¹' Ω
  locallyAC : LocallyAC (height F Φ) (segment I Ω Φ φ)
  exceptions : ∃ E : Set ℝ, E.Countable ∧ E ⊆ segment I Ω Φ φ ∧
    (∀ θ ∈ interior (segment I Ω Φ φ) \ E, DifferentiableAt ℝ (height F Φ) θ) ∧
    (∀ θ ∈ interior (segment I Ω Φ φ) \ E, θ < φ → 0 < deriv (height F Φ) θ) ∧
    (∀ θ ∈ interior (segment I Ω Φ φ) \ E, φ < θ → deriv (height F Φ) θ < 0)

theorem segment_ordConnected (I : Set ℝ) (Ω : Set ℂ) (Φ : ℝ → ℂ) (φ : ℝ) :
    (segment I Ω Φ φ).OrdConnected := isPreconnected_connectedComponentIn.ordConnected

theorem segment_subset (I : Set ℝ) (Ω : Set ℂ) (Φ : ℝ → ℂ) (φ : ℝ) :
    segment I Ω Φ φ ⊆ I ∩ Φ ⁻¹' Ω := connectedComponentIn_subset _ _

/-- Absolute continuity and an a.e. derivative sign give a secant inequality.
The exceptional set is countable, rather than assumed empty. -/
theorem ac_le_of_deriv_nonneg (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval g a b) (E : Set ℝ) (hE : E.Countable)
    (hd : ∀ x ∈ Ioo a b \ E, 0 ≤ deriv g x) : g a ≤ g b := by
  have hcount : (insert a (insert b E)).Countable := (hE.insert b).insert a
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc a b → 0 ≤ deriv g x := by
    filter_upwards [hcount.ae_notMem volume] with x hx hxab
    have hxa : x ≠ a := fun h => hx (by simp [h])
    have hxb : x ≠ b := fun h => hx (by simp [h])
    have hxE : x ∉ E := fun h => hx (by simp [h])
    exact hd x ⟨⟨lt_of_le_of_ne hxab.1 hxa.symm, lt_of_le_of_ne hxab.2 hxb⟩, hxE⟩
  have hi : 0 ≤ ∫ x in a..b, deriv g x :=
    intervalIntegral.integral_nonneg_of_ae_restrict hab
      ((ae_restrict_iff' measurableSet_Icc).mpr hae)
  rw [hac.integral_deriv_eq_sub] at hi
  linarith

theorem IsCurve.left_mono {I : Set ℝ} {Ω : Set ℂ} {F : ℂ → ℂ} {Φ : ℝ → ℂ} {φ : ℝ}
    (D : IsCurve I Ω F Φ φ) : MonotoneOn (height F Φ) (segment I Ω Φ φ ∩ Iic φ) := by
  intro a ha b hb hab
  obtain ⟨E, hE, _, _, hpos, _⟩ := D.exceptions
  apply ac_le_of_deriv_nonneg _ a b hab (D.locallyAC a ha.1 b hb.1) E hE
  intro x hx
  have hsub : Ioo a b ⊆ segment I Ω Φ φ :=
    fun z hz => (segment_ordConnected I Ω Φ φ).out ha.1 hb.1 ⟨hz.1.le, hz.2.le⟩
  have hxint : x ∈ interior (segment I Ω Φ φ) := interior_maximal hsub isOpen_Ioo hx.1
  exact (hpos x ⟨hxint, hx.2⟩ (hx.1.2.trans_le hb.2)).le

theorem IsCurve.right_anti {I : Set ℝ} {Ω : Set ℂ} {F : ℂ → ℂ} {Φ : ℝ → ℂ} {φ : ℝ}
    (D : IsCurve I Ω F Φ φ) : AntitoneOn (height F Φ) (segment I Ω Φ φ ∩ Ici φ) := by
  intro a ha b hb hab
  obtain ⟨E, hE, _, _, _, hneg⟩ := D.exceptions
  have h := ac_le_of_deriv_nonneg (fun x => -height F Φ x) a b hab
    (D.locallyAC a ha.1 b hb.1).neg E hE ?_
  · linarith
  intro x hx
  have hsub : Ioo a b ⊆ segment I Ω Φ φ :=
    fun z hz => (segment_ordConnected I Ω Φ φ).out ha.1 hb.1 ⟨hz.1.le, hz.2.le⟩
  have hxint : x ∈ interior (segment I Ω Φ φ) := interior_maximal hsub isOpen_Ioo hx.1
  rw [deriv.fun_neg]
  exact neg_nonneg.mpr (hneg x ⟨hxint, hx.2⟩ (ha.2.trans_lt hx.1.1)).le

end Descent
