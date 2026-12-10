module
public import Bernoulli.GaussianMomentRatios
public import Bernoulli.CurvaturePowers

/-! The coefficient estimates with the exact saddle curvature. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology
namespace Saddle

theorem localErrorConstant_nonneg (K Q : ℝ) (n : ℕ) (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    0 ≤ localErrorConstant K Q n := by
  have h₁ := absMoment_nonneg (n + 1) (1 / 4)
  have h₃ := absMoment_nonneg (n + 3) (1 / 4)
  have h₂ := absMoment_nonneg (n + 3) (1 / 2)
  dsimp [localErrorConstant, polyErrorConstant]
  positivity

end Saddle
namespace CollisionTail
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : DecouplingModel T)

theorem DecouplingModel.coefficient_curvature_estimates (t : T) (m : ℕ) (K Q r θ : ℝ)
    (C : SaddleCertificate M.scales M.phase t m K Q r)
    (D : SpliceCertificate M.scales.spatial M.domain (M.phase t m) (saddle (M.phase t m)) θ)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hr₁ : r ≤ 1) (hθ : 0 < θ) (hπ : θ < Real.pi)
    (hφr : Splice.phi M.scales.spatial.bounds.Rcircle θ ≤ r)
    (hδ : 0 < phaseCutoff (M.phase t m))
    (hδφ : phaseCutoff (M.phase t m) < Splice.phi M.scales.spatial.bounds.Rcircle θ)
    (hδQ : Q * phaseCutoff (M.phase t m) ≤ 1 / 4)
    (hP : ‖M.leading t m‖ / 2 ≤ ‖(M.probability t 0 m : ℂ)‖)
    (hexp : saddleCurvature (M.phase t m) *
      Real.exp (-(saddleCurvature (M.phase t m)) ^ (1 / 3 : ℝ) / 4) ≤ 1) :
    let b := saddleCurvature (M.phase t m)
    let Dn := fun n => Saddle.localErrorConstant K Q n / Real.sqrt (2 * Real.pi)
    let B := M.scales.spatial.bounds.B₁ * Real.sqrt (2 * Real.pi) * Saddle.tailConstant M.scales.spatial K θ 0
    (∀ n : ℕ, Odd n → ‖M.eta t m n‖ ≤ 2 * Dn n * b ^ (-((n : ℝ) + 1) / 2)) ∧
    (∀ k : ℕ, ‖M.eta t m (2 * k) -
        (-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) * (b ^ (-(k : ℝ)) : ℝ)‖ ≤
      2 * (Dn (2 * k) + ((2 * k - 1).doubleFactorial : ℝ) * (Dn 0 + B)) *
        b ^ (-((2 * k : ℕ) + 1 : ℝ) / 2)) := by
  let b := saddleCurvature (M.phase t m)
  let Dn := fun n => Saddle.localErrorConstant K Q n / Real.sqrt (2 * Real.pi)
  let B := M.scales.spatial.bounds.B₁ * Real.sqrt (2 * Real.pi) * Saddle.tailConstant M.scales.spatial K θ 0
  have hb : 0 < b := C.curvature_pos
  have hD (n : ℕ) : 0 ≤ Dn n := div_nonneg (Saddle.localErrorConstant_nonneg K Q n hK hQ) (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := by
    dsimp [B, Saddle.tailConstant, Saddle.contourLength, Saddle.contourRadius]
    have hL := M.scales.spatial.bounds.L_pos
    have hB₁ := M.scales.spatial.bounds.B₁_pos
    have hR := M.scales.spatial.bounds.Rcircle_pos
    have hRtwo := M.scales.spatial.bounds.Rtwo_pos
    have hφ := D.phi_pos
    positivity
  have hδr := hδφ.le.trans hφr
  have hL := M.leading_pos t m hb
  have hlocal (n : ℕ) := M.local_relative_error t m K Q r C hK hQ hr₁ hδr hδQ n
  have hfull := M.decomposition t m K Q r θ C D hθ hπ hδ.le hδφ.le hδr 0
  change (M.probability t 0 m : ℂ) = Saddle.localMoment M.scales.spatial.rate m (M.phase t m)
    (saddle (M.phase t m)) (phaseCutoff (M.phase t m)) 0 + M.tail θ t 0 m at hfull
  have htail := M.tail_relative_bound t m K Q r θ C D hK hQ hr₁ hθ hπ hφr hδ hδφ hδQ 0
  have herr : ‖(M.probability t 0 m : ℂ) - M.leading t m‖ ≤
      (Dn 0 * b ^ (-(1 / 2 : ℝ)) + B * b ^ (1 / 2 : ℝ) * Real.exp (-b ^ (1 / 3 : ℝ) / 4)) * ‖M.leading t m‖ := by
    have hh := norm_add_le
      (Saddle.localMoment M.scales.spatial.rate m (M.phase t m) (saddle (M.phase t m))
        (phaseCutoff (M.phase t m)) 0 - M.leading t m) (M.tail θ t 0 m)
    rw [show Saddle.localMoment M.scales.spatial.rate m (M.phase t m) (saddle (M.phase t m))
        (phaseCutoff (M.phase t m)) 0 - M.leading t m + M.tail θ t 0 m =
        (M.probability t 0 m : ℂ) - M.leading t m by rw [hfull]; ring] at hh
    have hh₀ := hlocal 0
    norm_num only [Nat.cast_zero, zero_add] at hh₀
    dsimp [Dn, B, b, DecouplingModel.leading] at *
    nlinarith [hh₀]
  constructor
  · intro n hn
    have hi := hlocal n
    rw [Saddle.gaussianLocalMoment_odd_eq_zero _ _ _ _ _ n hn, sub_zero] at hi
    have hp : 0 < ‖(M.probability t 0 m : ℂ)‖ := by linarith
    dsimp [DecouplingModel.eta, Saddle.eta]
    rw [norm_div]
    apply (div_le_iff₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_left hP
      (show 0 ≤ 2 * Dn n * b ^ (-((n : ℝ) + 1) / 2) by have hd := hD n; positivity)
    nlinarith [hi]
  · intro k
    let q : ℝ := ((2 * k - 1).doubleFactorial : ℝ)
    let A : ℂ := (-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) * (b ^ (-(k : ℝ)) : ℝ)
    have hAnorm : ‖A‖ = q * b ^ (-(k : ℝ)) := by
      simp only [A, q, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hb _)]
    have hi := hlocal (2 * k)
    rw [Saddle.gaussianLocalMoment_even_factor _ _ _ _ b hb k] at hi
    have hh := Saddle.ratio_error_relative _ (M.probability t 0 m : ℂ) (M.leading t m) A
      (Dn (2 * k) * b ^ (-((2 * k : ℕ) + 1 : ℝ) / 2))
      (Dn 0 * b ^ (-(1 / 2 : ℝ)) + B * b ^ (1 / 2 : ℝ) * Real.exp (-b ^ (1 / 3 : ℝ) / 4)) hL hP hi herr
    change ‖M.eta t m (2 * k) - A‖ ≤ _ at hh
    rw [hAnorm] at hh
    have hp₁ : b ^ (-(k : ℝ)) * b ^ (-(1 / 2 : ℝ)) = b ^ (-((2 * k : ℕ) + 1 : ℝ) / 2) := by
      rw [← Real.rpow_add hb]
      congr 1; push_cast; ring
    have hp₂ : b ^ (-(k : ℝ)) * b ^ (1 / 2 : ℝ) = b ^ (-((2 * k : ℕ) + 1 : ℝ) / 2) * b := by
      calc
        _ = b ^ (-(k : ℝ) + 1 / 2) := (Real.rpow_add hb _ _).symm
        _ = b ^ (-((2 * k : ℕ) + 1 : ℝ) / 2 + 1) := by congr 1; push_cast; ring
        _ = b ^ (-((2 * k : ℕ) + 1 : ℝ) / 2) * b ^ (1 : ℝ) := Real.rpow_add hb _ _
        _ = _ := by rw [Real.rpow_one]
    have ht := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ q * B * b ^ (-((2 * k : ℕ) + 1 : ℝ) / 2) by dsimp [q]; positivity)
    apply hh.trans
    dsimp [A]
    have hmain : q * b ^ (-(k : ℝ)) * (Dn 0 * b ^ (-(1 / 2 : ℝ)) +
        B * b ^ (1 / 2 : ℝ) * Real.exp (-b ^ (1 / 3 : ℝ) / 4)) =
        q * Dn 0 * (b ^ (-(k : ℝ)) * b ^ (-(1 / 2 : ℝ))) +
        q * B * (b ^ (-(k : ℝ)) * b ^ (1 / 2 : ℝ)) * Real.exp (-b ^ (1 / 3 : ℝ) / 4) := by ring
    rw [hmain, hp₁, hp₂]
    dsimp [b] at *
    nlinarith

end CollisionTail
