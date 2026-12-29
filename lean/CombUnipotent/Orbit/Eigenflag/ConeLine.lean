import CombUnipotent.Orbit.Eigenflag.ConeEvaluation

/-! # Extracting homogeneous coefficients on a line -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  {S : Set ((R →ₐ[k] k) × (σ → k))} {x : R →ₐ[k] k} {z : σ → k}

/-- Recover the homogeneous parts of a polynomial from its
restrictions to the scalar lines through a cone point. -/
theorem components_vanish [Infinite k] {p : MvPolynomial σ R}
    (hp : ∀ c : k, cone_eval x (c • z) p = 0) (d : ℕ) :
    cone_eval x z (homogeneousComponent d p) = 0 := by
  by_cases hd : p.totalDegree < d
  · rw [homogeneousComponent_eq_zero d p hd,map_zero]
  let D := Finset.range (p.totalDegree + 1)
  let q := ∑ i ∈ D, Polynomial.monomial i (cone_eval x z (homogeneousComponent i p))
  have he : q = 0 := by
    apply Polynomial.funext
    intro c
    have h := congrArg (cone_eval x (c • z)) (sum_homogeneousComponent p)
    rw [map_sum,hp] at h
    rw [Polynomial.eval_zero]
    unfold q
    rw [Polynomial.eval_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
    rw [Polynomial.eval_monomial,cone_eval_smul (homogeneousComponent_isHomogeneous i p),mul_comm]
  have hm : d ∈ D := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt hd))
  have hc := congrArg (fun t : Polynomial k ↦ t.coeff d) he
  simpa only [q,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial_apply,
    Finset.sum_ite_eq,ite_eq_left hm,Polynomial.coeff_zero] using hc

end BMSZ.Orbit.Eigenflag
