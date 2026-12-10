module
public import Bernoulli.ComplementDecay

/-! The parameter intervals of the complementary contour, including its joins. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Set
namespace Splice

theorem curve_eq_red_outer (f : ℂ → ℂ) (u R θ x : ℝ) (hφ : 0 < phi R θ)
    (hx : phi R θ ≤ |x|) : curve f u R θ x = red f u R θ x := by
  by_cases hi : x ∈ Icc (-phi R θ) (phi R θ)
  · have he : x = -phi R θ ∨ x = phi R θ := by
      rcases le_abs.mp hx with hh | hh
      · exact Or.inr (by linarith [hi.2])
      · exact Or.inl (by linarith [hi.1])
    rw [curve, ite_eq_left hi]
    rcases he with rfl | rfl
    · exact (join_neg f u R θ hφ.ne').symm
    · exact (join_pos f u R θ hφ.ne').symm
  · simp only [curve, ite_eq_right hi]

theorem blue_mem_complement (f : ℂ → ℂ) (u R θ δ x : ℝ) (hR : 0 < R)
    (hθ : 0 < θ) (hπ : θ < Real.pi) (hx : δ ≤ |x|) (hφ : |x| ≤ phi R θ) :
    LocalDescent.curve f u x ∈ EndpointReduction.longTrace (curve f u R θ) (extent R θ) δ := by
  refine ⟨x, ⟨hx, hφ.trans (phi_lt_extent hR hθ hπ).le⟩, ?_⟩
  simp only [curve, ite_eq_left (show x ∈ Icc (-phi R θ) (phi R θ) from abs_le.mp hφ)]

theorem circle_mem_complement (f : ℂ → ℂ) (u R θ δ a : ℝ) (hR : 0 < R)
    (hθ : 0 < θ) (hπ : θ < Real.pi) (hδ : δ ≤ phi R θ)
    (ha : a ∈ Icc (θ - 2 * Real.pi) (-θ)) :
    Descent.circle (center f u R θ) R a ∈
      EndpointReduction.longTrace (curve f u R θ) (extent R θ) δ := by
  have hp := phi_pos hR hθ hπ
  have hs := speed_pos hR hθ hπ
  have he := speed_extent hθ.ne' hp.ne'
  have hsp := speed_phi hp.ne'
  have hi : Descent.circle (center f u R θ) R a ∈
      Descent.circle (center f u R θ) R '' (Icc (-Real.pi) (-θ) ∪ Icc θ Real.pi) := by
    rw [← long_trace _ _ θ hθ hπ]
    exact ⟨a, ha, rfl⟩
  obtain ⟨v, hv, hvz⟩ := hi
  let x := v / speed R θ
  have hxv : speed R θ * x = v := mul_div_cancel₀ v hs.ne'
  have hxo : phi R θ ≤ |x| := by
    rcases hv with hv | hv
    · have hx : x ≤ -phi R θ := by nlinarith [hv.2]
      exact le_trans (by linarith) (neg_le_abs x)
    · have hx : phi R θ ≤ x := by nlinarith [hv.1]
      exact hx.trans (le_abs_self x)
  have hxi : |x| ≤ extent R θ := by
    apply abs_le.mpr
    rcases hv with hv | hv
    all_goals constructor <;> nlinarith [hv.1, hv.2]
  refine ⟨x, ⟨hδ.trans hxo, hxi⟩, ?_⟩
  rw [curve_eq_red_outer f u R θ x hp hxo, red, hxv]
  exact hvz

end Splice
