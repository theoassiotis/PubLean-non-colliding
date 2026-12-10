module
public import Bernoulli.SpliceGeometry

/-! Pasting at two matching endpoints; continuity, local derivatives, and AC. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set Filter Metric
open scoped Topology ContDiff
namespace Splice

noncomputable def patch {E : Type} (f g : ℝ → E) (a b x : ℝ) : E :=
  if x ∈ Icc a b then f x else g x
noncomputable def clamp (a b : ℝ) (hab : a ≤ b) (x : ℝ) : ℝ := projIcc a b hab x

theorem clamp_lipschitz (a b : ℝ) (hab : a ≤ b) : LipschitzWith 1 (clamp a b hab) :=
  LipschitzWith.projIcc hab

theorem patch_eq_clamp {E : Type} [AddCommGroup E] (f g : ℝ → E) (a b : ℝ)
    (hab : a ≤ b) (ha : f a = g a) (hb : f b = g b) (x : ℝ) :
    patch f g a b x = g x + (f (clamp a b hab x) - g (clamp a b hab x)) := by
  by_cases hx : x ∈ Icc a b
  · simp [patch, hx, clamp, projIcc_of_mem hab hx]
  · rcases not_and_or.mp hx with hx | hx
    · simp [patch, show x ∉ Icc a b from fun h => hx h.1, clamp,
        projIcc_of_le_left hab (le_of_not_ge hx), ha]
    · simp [patch, show x ∉ Icc a b from fun h => hx h.2, clamp,
        projIcc_of_right_le hab (le_of_not_ge hx), hb]

theorem patch_continuous {E : Type} [NormedAddCommGroup E] (f g : ℝ → E)
    (a b : ℝ) (hab : a ≤ b) (ha : f a = g a) (hb : f b = g b)
    (hf : Continuous f) (hg : Continuous g) : Continuous (patch f g a b) := by
  have heq : patch f g a b = fun x => g x + (f (clamp a b hab x) - g (clamp a b hab x)) :=
    funext (patch_eq_clamp f g a b hab ha hb)
  rw [heq]
  exact hg.add ((hf.comp (clamp_lipschitz a b hab).continuous).sub
    (hg.comp (clamp_lipschitz a b hab).continuous))

theorem patch_AC (f g : ℝ → ℝ) (a b c d : ℝ) (hab : a ≤ b)
    (ha : f a = g a) (hb : f b = g b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hg' : ContDiffOn ℝ 1 g (uIcc c d)) :
    AbsolutelyContinuousOnInterval (patch f g a b) c d := by
  obtain ⟨Kf, hKf⟩ := (hf.sub hg).exists_lipschitzOnWith (by norm_num) (convex_Icc a b) isCompact_Icc
  obtain ⟨Kg, hKg⟩ := hg'.exists_lipschitzOnWith (by norm_num) (convex_uIcc c d) isCompact_uIcc
  have hc : MapsTo (clamp a b hab) (uIcc c d) (Icc a b) := fun x _ => (projIcc a b hab x).property
  have hl := hKg.add (hKf.comp (clamp_lipschitz a b hab).lipschitzOnWith hc)
  apply hl.absolutelyContinuousOnInterval.congr
  intro x _
  exact (patch_eq_clamp f g a b hab ha hb x).symm

theorem patch_eq_near_inside {E : Type} (f g : ℝ → E) (a b x : ℝ) (hx : x ∈ Ioo a b) :
    patch f g a b =ᶠ[𝓝 x] f := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  simp only [patch, ite_eq_left (Ioo_subset_Icc_self hy)]

theorem patch_eq_near_outside {E : Type} (f g : ℝ → E) (a b x : ℝ) (hx : x ∉ Icc a b) :
    patch f g a b =ᶠ[𝓝 x] g := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
  simp only [patch, ite_eq_right hy]

end Splice
