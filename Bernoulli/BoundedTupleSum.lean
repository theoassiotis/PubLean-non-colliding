module
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! Infinite notation for finite-support sums over natural-number tuples. -/
@[expose] public section
set_option autoImplicit false
namespace FiniteDeterminantExpansion

theorem tsum_bounded_tuples {N : ℕ} (M : ℕ) (F : (Fin N → ℕ) → ℂ)
    (hz : ∀ n, (∃ i, M < n i) → F n = 0) :
    (∑' n, F n) = ∑ n : Fin N → Fin (M + 1), F (fun i => (n i).val) := by
  classical
  let g : (Fin N → Fin (M + 1)) → (Fin N → ℕ) := fun n i => (n i).val
  have hg : Function.Injective g := by
    intro a b hab
    funext i
    exact Fin.ext (congrFun hab i)
  have hs : Function.support F ⊆ Set.range g := by
    intro n hn
    have hb : ∀ i, n i ≤ M := by
      intro i
      by_contra h
      exact hn (hz n ⟨i, lt_of_not_ge h⟩)
    exact ⟨(fun i => ⟨n i, Nat.lt_succ_of_le (hb i)⟩), rfl⟩
  have hh := hg.tsum_eq hs
  rw [tsum_fintype] at hh
  exact hh.symm

end FiniteDeterminantExpansion
