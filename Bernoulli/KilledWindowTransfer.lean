module
public import Bernoulli.WindowKernelComparison

/-! The window-restricted killed expectation is the ordered kernel-ratio
expectation under the independent all-zero starting law. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Complex Set Filter
open scoped Topology NNReal
namespace CollisionTail.KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : KarlinMcGregorModel T)

theorem base_probability_positive : ∀ᶠ t in atTop, ∀ m, M.scales.inWindow t m →
    0 < M.decoupling.probability t 0 m := by
  obtain ⟨_, _, _, _, _, ht⟩ := M.decoupling.decoupling_estimate
  simp only [M.same_scales] at ht
  exact ht.mono (fun t ht m hm => (ht m hm).1)

theorem orderedRatio_atom_identity {N : ℕ} (t : T) (x y : Fin N → ℕ) (hx : StrictMono x)
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (hbase : ∀ i, 0 < M.decoupling.probability t 0 (y i)) :
    ((M.toGaussianModel.productLaw t (fun _ => 0)).real {y} : ℂ) * M.orderedRatioObservable t x F y =
      ((M.toGaussianModel.productLaw t x).real {y} : ℂ) * M.killedObservable t x F y := by
  classical
  rw [killedObservable, ← mul_assoc, ← Complex.ofReal_mul, M.killedDensity_mass]
  by_cases hy : StrictMono y
  · rw [orderedRatioObservable, ite_eq_left hy]
    rw [M.product_atom, Complex.ofReal_prod, M.killed_determinant t x y hx hy]
    have hmat : (Matrix.of fun i j => (M.decoupling.probability t (x i) (y j) : ℂ)) =
        (Matrix.of fun i j => (M.decoupling.probability t 0 (y j) : ℂ) *
          (Matrix.of fun i j => M.decoupling.kernelRatio t (x i) (y j)) i j) := by
      ext i j
      simp only [Matrix.of_apply, DecouplingModel.kernelRatio]
      have hp : (M.decoupling.probability t 0 (y j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hbase j).ne'
      field_simp
    have hmap := RingHom.map_det Complex.ofRealHom
      (Matrix.of fun i j => M.decoupling.probability t (x i) (y j))
    change ((Matrix.of fun i j => M.decoupling.probability t (x i) (y j)).det : ℂ) =
      (Matrix.of fun i j => (M.decoupling.probability t (x i) (y j) : ℂ)).det at hmap
    rw [hmap, hmat, Matrix.det_mul_row]
    ring
  · rw [orderedRatioObservable, ite_eq_right hy, M.killed_outside t x y hy,
      Complex.ofReal_zero, zero_mul, mul_zero]

theorem window_change_initial {N : ℕ} (t : T) (x : Fin N → ℕ) (hx : StrictMono x)
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (hbase : ∀ m, M.scales.inWindow t m → 0 < M.decoupling.probability t 0 m)
    (hi₀ : IntegrableOn (M.orderedRatioObservable t x F) (M.toGaussianModel.productWindow t)
      (M.toGaussianModel.productLaw t (fun _ => 0)))
    (hi : IntegrableOn (M.killedObservable t x F) (M.toGaussianModel.productWindow t)
      (M.toGaussianModel.productLaw t x)) :
    (∫ y in M.toGaussianModel.productWindow t, M.killedObservable t x F y
      ∂M.toGaussianModel.productLaw t x) =
      ∫ y in M.toGaussianModel.productWindow t, M.orderedRatioObservable t x F y
        ∂M.toGaussianModel.productLaw t (fun _ => 0) := by
  rw [setIntegral_countable _ (Set.to_countable _) hi, setIntegral_countable _ (Set.to_countable _) hi₀]
  apply tsum_congr
  intro y
  rw [Complex.real_smul, Complex.real_smul]
  exact (M.orderedRatio_atom_identity t x y.val hx F (fun i => hbase _ (y.property i))).symm

end CollisionTail.KarlinMcGregorModel
