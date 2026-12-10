module

public import Bernoulli.PureBirthPaths
public import Mathlib.Order.Interval.Finset.Fin

/-! Chamber survival of the embedded history is exactly survival at every
real time for any strictly increasing realization of its potential epochs. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace PureBirth

/-- Epoch zero is the initial time; subsequent epochs perform the successive
updates. The path is right-continuous and constant between epochs. -/
noncomputable def stateAtTime {N n : ℕ} (x : Config N)
    (p : Bernoulli.History (Config N) n) (epoch : Fin (n + 1) → ℝ) (u : ℝ) : Config N :=
  WeightedPaths.stateAt id x p ((Finset.univ.filter (fun k => epoch k ≤ u)).card - 1)

theorem epoch_count {n : ℕ} (epoch : Fin (n + 1) → ℝ) (he : StrictMono epoch)
    (k : Fin (n + 1)) : (Finset.univ.filter (fun j => epoch j ≤ epoch k)).card = k.val + 1 := by
  have hset : Finset.univ.filter (fun j => epoch j ≤ epoch k) = Finset.Iic k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    exact he.le_iff_le
  rw [hset, Fin.card_Iic]

theorem stateAtTime_epoch {N n : ℕ} (x : Config N)
    (p : Bernoulli.History (Config N) n) (epoch : Fin (n + 1) → ℝ)
    (he : StrictMono epoch) (k : Fin (n + 1)) :
    stateAtTime x p epoch (epoch k) = WeightedPaths.stateAt id x p k.val := by
  simp only [stateAtTime, epoch_count epoch he, Nat.add_sub_cancel]

/-- Equation (4): every real time in the closed interval is tested, including
both endpoints. Survival does not depend on the locations of the epochs. -/
theorem survives_iff_all_real_times {N n : ℕ} (r s : ℝ) (x : Config N)
    (p : Bernoulli.History (Config N) n) (epoch : Fin (n + 1) → ℝ)
    (he : StrictMono epoch) (hr : epoch 0 = r) (hs : epoch (Fin.last n) ≤ s) :
    Survives x p ↔ ∀ u, r ≤ u → u ≤ s → StrictMono (stateAtTime x p epoch u) := by
  rw [survives_iff_all_updates]
  constructor
  · intro hp u _ _
    apply hp
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin (n + 1))))
      (p := fun k => epoch k ≤ u)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  · intro hp k hk
    let i : Fin (n + 1) := ⟨k, by omega⟩
    have hlo : r ≤ epoch i := hr ▸ he.monotone (Fin.zero_le i)
    have hhi : epoch i ≤ s := (he.monotone (Fin.le_last i)).trans hs
    have h := hp (epoch i) hlo hhi
    simpa only [stateAtTime_epoch x p epoch he i] using h

end PureBirth
