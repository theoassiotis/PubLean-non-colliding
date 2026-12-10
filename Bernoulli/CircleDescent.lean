module

public import Bernoulli.DescentCurve
public import Bernoulli.DescentLogNorm

/-! A signed-pole criterion proving that the explicit circle is a descent curve. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Filter Set
open scoped Topology ContDiff

namespace Descent

theorem phase_circle_bracket_neg {ι : Type} [Fintype ι] [Nonempty ι]
    (c : ℝ) (pole weight : ι → ℝ) (u R θ : ℝ) (hc : c ≤ 0)
    (hcoeff : ∀ i, weight i * (u + R - pole i) < 0)
    (h : ∀ i, circle u R θ ≠ (pole i : ℂ)) :
    c + ∑ i, weight i * (u + R - pole i) / distanceSq (pole i) u R θ < 0 := by
  have hs : (∑ i, weight i * (u + R - pole i) / distanceSq (pole i) u R θ) < 0 :=
    Finset.sum_neg (fun i _ => div_neg_of_neg_of_pos (hcoeff i) (distanceSq_pos _ _ _ _ (h i)))
      Finset.univ_nonempty
  linarith

/-- The finite signed-pole phase descends on the actual connected component of
I ∩ Φ⁻¹(Ω). No exceptional parameter inside this segment is needed. -/
theorem circle_isCurve {ι : Type} [Fintype ι] [Nonempty ι]
    (c : ℝ) (pole weight : ι → ℝ) (u R : ℝ) (Ω : Set ℂ)
    (hR : 0 < R) (hc : c ≤ 0) (ha : ∀ i, pole i ≠ 0)
    (hcoeff : ∀ i, weight i * (u + R - pole i) < 0)
    (hbase : (u : ℂ) ∈ Ω)
    (havoid : ∀ θ ∈ Ico (-Real.pi) Real.pi, circle u R θ ∈ Ω → ∀ i,
      circle u R θ ≠ (pole i : ℂ)) :
    IsCurve (Ico (-Real.pi) Real.pi) Ω (LogPhase.phase c pole weight) (circle u R) 0 := by
  let I := Ico (-Real.pi) Real.pi
  let F := LogPhase.phase c pole weight
  let K := segment I Ω (circle u R) 0
  have hsub : K ⊆ I ∩ (circle u R) ⁻¹' Ω := segment_subset I Ω (circle u R) 0
  have hav (θ : ℝ) (hθ : θ ∈ K) : ∀ i, circle u R θ ≠ (pole i : ℂ) :=
    havoid θ (hsub hθ).1 (hsub hθ).2
  have hint : interior K ⊆ Ioo (-Real.pi) Real.pi := by
    simpa only [I, interior_Ico] using interior_mono (hsub.trans inter_subset_left)
  have hder (θ : ℝ) (hθ : θ ∈ K) :
      deriv (height F (circle u R)) θ = R * Real.sin θ *
        (c + ∑ i, weight i * (u + R - pole i) / distanceSq (pole i) u R θ) := by
    convert! (phase_real_hasDerivAt c pole weight u R θ ha (hav θ hθ)).deriv using 1
  refine ⟨ordConnected_Ico, (circle_contDiff u R).continuous.continuousOn,
    circle_injective u R hR, ?_, ?_, ∅, countable_empty, empty_subset _, ?_, ?_, ?_⟩
  · refine ⟨⟨by linarith [Real.pi_pos], Real.pi_pos⟩, ?_⟩
    simpa only [mem_preimage, circle_zero] using hbase
  · intro a haK b hbK
    apply ContDiffOn.absolutelyContinuousOnInterval
    intro θ hθ
    have hKθ := (segment_ordConnected I Ω (circle u R) 0).uIcc_subset haK hbK hθ
    convert! (phase_real_contDiffAt c pole weight u R θ ha (hav θ hKθ)).contDiffWithinAt using 1
  · intro θ hθ
    have hk : θ ∈ K := interior_subset hθ.1
    exact (phase_real_hasDerivAt c pole weight u R θ ha (hav θ hk)).differentiableAt
  · intro θ hθ hneg
    have hk : θ ∈ K := interior_subset hθ.1
    have hangle := hint hθ.1
    rw [hder θ hk]
    have hs : Real.sin θ < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [hangle.1])
      rw [Real.sin_neg] at h
      linarith
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hR hs)
      (phase_circle_bracket_neg c pole weight u R θ hc hcoeff (hav θ hk))
  · intro θ hθ hpos
    have hk : θ ∈ K := interior_subset hθ.1
    have hangle := hint hθ.1
    rw [hder θ hk]
    exact mul_neg_of_pos_of_neg (mul_pos hR (Real.sin_pos_of_pos_of_lt_pi hpos hangle.2))
      (phase_circle_bracket_neg c pole weight u R θ hc hcoeff (hav θ hk))

end Descent
