module
public import Bernoulli.SpliceInjective

/-! Descent survives the two exact joins. The exceptional sets remain countable. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Set Filter
open scoped Topology ContDiff
namespace Splice

theorem height_patch (f : ℂ → ℂ) (u R θ : ℝ) :
    Descent.height f (curve f u R θ) = patch (Descent.height f (LocalDescent.curve f u))
      (Descent.height f (red f u R θ)) (-phi R θ) (phi R θ) := by
  funext x
  unfold Descent.height curve patch
  split_ifs <;> rfl

theorem curve_isCurve (f : ℂ → ℂ) (u R θ ε : ℝ) (Ω : Set ℂ)
    (hR : 0 < R) (hθ : 0 < θ) (hπ : θ < Real.pi) (hφε : phi R θ < ε)
    (Dlocal : Descent.IsCurve (Ioo (-ε) ε) (ball (u : ℂ) ε) f (LocalDescent.curve f u) 0)
    (Dcirc : Descent.IsCurve (Ico (-Real.pi) Real.pi) Ω f
      (Descent.circle (center f u R θ) R) 0)
    (hlocal : ∀ x ∈ Icc (-phi R θ) (phi R θ), LocalDescent.curve f u x ∈ ball (u : ℂ) ε)
    (hlocalΩ : ∀ x ∈ Icc (-phi R θ) (phi R θ), LocalDescent.curve f u x ∈ Ω)
    (hcircΩ : ∀ a ∈ Ioo (-Real.pi) Real.pi, Descent.circle (center f u R θ) R a ∈ Ω)
    (hlocalC1 : ContDiffOn ℝ 1 (Descent.height f (LocalDescent.curve f u)) (Icc (-phi R θ) (phi R θ)))
    (hredC1 : ∀ x ∈ Ico (-extent R θ) (extent R θ), red f u R θ x ∈ Ω →
      ContDiffAt ℝ 1 (Descent.height f (red f u R θ)) x)
    (hinj : InjOn (curve f u R θ) (Ico (-extent R θ) (extent R θ))) :
    Descent.IsCurve (Ico (-extent R θ) (extent R θ)) Ω f (curve f u R θ) 0 := by
  let φ := phi R θ
  let U := extent R θ
  let q := speed R θ
  let I := Ico (-U) U
  let C := curve f u R θ
  let K := Descent.segment I Ω C 0
  let L := Descent.height f (LocalDescent.curve f u)
  let G := Descent.height f (red f u R θ)
  let A := Descent.height f (Descent.circle (center f u R θ) R)
  have hφ : 0 < φ := phi_pos hR hθ hπ
  have hφU : φ < U := phi_lt_extent hR hθ hπ
  have hq : 0 < q := speed_pos hR hθ hπ
  have hqφ : q * φ = θ := speed_phi hφ.ne'
  have hsub : K ⊆ I ∩ C ⁻¹' Ω := Descent.segment_subset I Ω C 0
  have hblueI : Icc (-φ) φ ⊆ I := by intro x hx; constructor <;> linarith [hx.1, hx.2]
  have hredΩblue (x : ℝ) (hx : x ∈ Icc (-φ) φ) : red f u R θ x ∈ Ω := by
    apply hcircΩ
    have hl := mul_le_mul_of_nonneg_left hx.1 hq.le
    have hh := mul_le_mul_of_nonneg_left hx.2 hq.le
    constructor <;> nlinarith
  have hredΩK (x : ℝ) (hx : x ∈ K) : red f u R θ x ∈ Ω := by
    by_cases hb : x ∈ Icc (-φ) φ
    · exact hredΩblue x hb
    · have hh := (hsub hx).2
      change (if x ∈ Icc (-φ) φ then LocalDescent.curve f u x else red f u R θ x) ∈ Ω at hh
      rwa [ite_eq_right hb] at hh
  have hlocalK : Ioo (-φ) φ ⊆ interior (Descent.segment (Ioo (-ε) ε)
      (ball (u : ℂ) ε) (LocalDescent.curve f u) 0) := by
    apply interior_maximal _ isOpen_Ioo
    apply isPreconnected_Ioo.subset_connectedComponentIn ⟨by linarith, hφ⟩
    intro x hx
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hlocal x (Ioo_subset_Icc_self hx)⟩
  have hcircK : Ioo (-Real.pi) Real.pi ⊆ interior
      (Descent.segment (Ico (-Real.pi) Real.pi) Ω (Descent.circle (center f u R θ) R) 0) := by
    apply interior_maximal _ isOpen_Ioo
    apply isPreconnected_Ioo.subset_connectedComponentIn ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
    intro a ha
    exact ⟨⟨ha.1.le, ha.2⟩, hcircΩ a ha⟩
  obtain ⟨EL, hEL, _, hdL, hpL, hnL⟩ := Dlocal.exceptions
  obtain ⟨EA, hEA, _, hdA, hpA, hnA⟩ := Dcirc.exceptions
  let E := (EL ∪ (fun x : ℝ => q * x) ⁻¹' EA ∪ {-φ, φ}) ∩ K
  have hE : E.Countable :=
    ((hEL.union (hEA.preimage (fun x y h => mul_left_cancel₀ hq.ne' h))).union
      (toFinite ({-φ, φ} : Set ℝ)).countable).mono inter_subset_left
  have hjL : L (-φ) = G (-φ) := congrArg (fun z : ℂ => (f z).re) (join_neg f u R θ hφ.ne').symm
  have hjR : L φ = G φ := congrArg (fun z : ℂ => (f z).re) (join_pos f u R θ hφ.ne').symm
  have hparts (x : ℝ) (hx : x ∈ interior K \ E) :
      DifferentiableAt ℝ (Descent.height f C) x ∧
      (x < 0 → 0 < deriv (Descent.height f C) x) ∧
      (0 < x → deriv (Descent.height f C) x < 0) := by
    have hxK : x ∈ K := interior_subset hx.1
    have hxE : x ∉ EL ∪ (fun y : ℝ => q * y) ⁻¹' EA ∪ {-φ, φ} :=
      fun hh => hx.2 ⟨hh, hxK⟩
    have hxL : x ∉ EL := fun hh => hxE (Or.inl (Or.inl hh))
    have hxA : q * x ∉ EA := fun hh => hxE (Or.inl (Or.inr hh))
    have hxa : x ≠ -φ := fun hh => hxE (Or.inr (by simp [hh]))
    have hxb : x ≠ φ := fun hh => hxE (Or.inr (by simp [hh]))
    by_cases hb : x ∈ Icc (-φ) φ
    · have hbi : x ∈ Ioo (-φ) φ := ⟨lt_of_le_of_ne hb.1 hxa.symm, lt_of_le_of_ne hb.2 hxb⟩
      have heq : Descent.height f C =ᶠ[𝓝 x] L := by
        rw [height_patch]
        exact patch_eq_near_inside L G (-φ) φ x hbi
      have hmem : x ∈ interior (Descent.segment (Ioo (-ε) ε) (ball (u : ℂ) ε)
          (LocalDescent.curve f u) 0) \ EL := ⟨hlocalK hbi, hxL⟩
      exact ⟨heq.differentiableAt_iff.mpr (hdL x hmem),
        fun hn => by rw [heq.deriv_eq]; exact hpL x hmem hn,
        fun hp => by rw [heq.deriv_eq]; exact hnL x hmem hp⟩
    · have hangle := scaled_angle hR hθ hπ (hsub hxK).1
      have hstrict : q * x ∈ Ioo (-Real.pi) Real.pi := by
        have hint : x ∈ Ioo (-U) U := by
          simpa only [I, interior_Ico] using
            (interior_mono ((hsub : K ⊆ I ∩ C ⁻¹' Ω).trans inter_subset_left)) hx.1
        have huq := speed_extent hθ.ne' hφ.ne'
        have hl := mul_lt_mul_of_pos_left hint.1 hq
        exact ⟨by nlinarith, hangle.2⟩
      have hmem : q * x ∈ interior (Descent.segment (Ico (-Real.pi) Real.pi) Ω
          (Descent.circle (center f u R θ) R) 0) \ EA := ⟨hcircK hstrict, hxA⟩
      have hder : HasDerivAt G (deriv A (q * x) * q) x := by
        convert! (hdA (q * x) hmem).hasDerivAt.comp x ((hasDerivAt_id x).const_mul q) using 1
        simp [A]
      have heq : Descent.height f C =ᶠ[𝓝 x] G := by
        rw [height_patch]
        exact patch_eq_near_outside L G (-φ) φ x hb
      refine ⟨heq.differentiableAt_iff.mpr hder.differentiableAt, ?_, ?_⟩
      · intro hn
        rw [heq.deriv_eq, hder.deriv]
        exact mul_pos (hpA (q * x) hmem (mul_neg_of_pos_of_neg hq hn)) hq
      · intro hp
        rw [heq.deriv_eq, hder.deriv]
        exact mul_neg_of_neg_of_pos (hnA (q * x) hmem (mul_pos hq hp)) hq
  refine ⟨ordConnected_Ico, (curve_continuous f u R θ hφ).continuousOn, hinj, ?_, ?_, E, hE,
    inter_subset_right, fun x hx => (hparts x hx).1,
    fun x hx => (hparts x hx).2.1, fun x hx => (hparts x hx).2.2⟩
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have h0 : (0 : ℝ) ∈ Icc (-φ) φ := ⟨by linarith, hφ.le⟩
    change (if 0 ∈ Icc (-φ) φ then LocalDescent.curve f u 0 else red f u R θ 0) ∈ Ω
    rw [ite_eq_left h0]
    exact hlocalΩ 0 h0
  · intro a ha b hb
    rw [height_patch]
    apply patch_AC L G (-φ) φ a b (by linarith) hjL hjR hlocalC1
    · intro x hx
      exact (hredC1 x (hblueI hx) (hredΩblue x hx)).contDiffWithinAt
    · intro x hx
      have hxK := (Descent.segment_ordConnected I Ω C 0).uIcc_subset ha hb hx
      exact (hredC1 x (hsub hxK).1 (hredΩK x hxK)).contDiffWithinAt

end Splice
