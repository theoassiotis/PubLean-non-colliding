module
public import Bernoulli.PrefactorTaylor

/-! Exact derivative Taylor formulas and the finite support of the rho
polynomials. These justify the truncation in Lemma 3.9. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Polynomial
namespace Inhomogeneous

theorem rho_derivative_eq_zero (rate : ℕ → ℝ) (x n : ℕ) (hx : x < n) :
    iteratedDeriv n (rho rate x) = 0 := by
  have he : rho rate x = fun w => (rhoPolynomial rate x).eval w :=
    funext (fun w => (rhoPolynomial_eval rate x w).symm)
  rw [he, polynomial_iteratedDeriv,
    Polynomial.iterate_derivative_eq_zero ((rhoPolynomial_natDegree_le rate x).trans_lt hx)]
  ext w
  simp

theorem rho_derivative_taylor (rate : ℕ → ℝ) (x n M : ℕ) (hx : x ≤ M) (u : ℂ) :
    iteratedDeriv n (rho rate x) u = ∑ k ∈ Finset.range (M + 1),
      iteratedDeriv (n + k) (rho rate x) 0 / (k.factorial : ℂ) * u ^ k := by
  let p := rhoPolynomial rate x
  let q := Polynomial.derivative^[n] p
  have he : rho rate x = fun w => p.eval w :=
    funext (fun w => (rhoPolynomial_eval rate x w).symm)
  have hn : q.natDegree < M + 1 :=
    ((Polynomial.natDegree_iterate_derivative p n).trans
      ((Nat.sub_le _ _).trans ((rhoPolynomial_natDegree_le rate x).trans hx))).trans_lt
        (Nat.lt_succ_self M)
  rw [he, polynomial_iteratedDeriv]
  change q.eval u = _
  rw [Polynomial.eval_eq_sum_range' hn]
  apply Finset.sum_congr rfl
  intro k _
  have hc := polynomial_taylor_coeff q 0 k
  rw [Polynomial.taylor_zero] at hc
  rw [hc]
  simp only [polynomial_iteratedDeriv]
  congr 2
  change (Polynomial.derivative^[k] (Polynomial.derivative^[n] p)).eval 0 =
    (Polynomial.derivative^[n + k] p).eval 0
  rw [← Function.iterate_add_apply, Nat.add_comm k n]

/-- A square pair-index truncation. Every omitted term has derivative order
above x and is zero, so the upper bound may be any M >= x. -/
theorem rho_weighted_taylor (rate : ℕ → ℝ) (x M : ℕ) (hx : x ≤ M)
    (u : ℂ) (η : ℕ → ℂ) :
    (∑ n ∈ Finset.range (x + 1), iteratedDeriv n (rho rate x) u / (n.factorial : ℂ) * η n) =
      ∑ p : Fin (M + 1) × Fin (M + 1),
        iteratedDeriv (p.1.val + p.2.val) (rho rate x) 0 /
          ((p.1.val.factorial : ℂ) * (p.2.val.factorial : ℂ)) * u ^ p.2.val * η p.1.val := by
  have hext : (∑ n ∈ Finset.range (x + 1), iteratedDeriv n (rho rate x) u / (n.factorial : ℂ) * η n) =
      ∑ n ∈ Finset.range (M + 1), iteratedDeriv n (rho rate x) u / (n.factorial : ℂ) * η n := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n hn hnx
    have hxn : x < n := by simp only [Finset.mem_range] at *; omega
    simp [rho_derivative_eq_zero rate x n hxn]
  rw [hext]
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun n => ∑ k : Fin (M + 1),
    iteratedDeriv (n + k.val) (rho rate x) 0 /
      ((n.factorial : ℂ) * (k.val.factorial : ℂ)) * u ^ k.val * η n) (M + 1)]
  apply Finset.sum_congr rfl
  intro n _
  rw [rho_derivative_taylor rate x n M hx u, Finset.sum_div, Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun k => iteratedDeriv (n + k) (rho rate x) 0 /
      ((n.factorial : ℂ) * (k.factorial : ℂ)) * u ^ k * η n) (M + 1)]
  apply Finset.sum_congr rfl
  intro k _
  ring

end Inhomogeneous
