import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Ideal

/-! # Components of the fibre equations in the projective grading -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial
open scoped Pointwise

variable {R σ : Type*} [CommRing R] {I : Ideal (MvPolynomial σ R)} {m : Ideal R}
  {h : MvPolynomial σ R} {n : ℕ}

/-- A homogeneous ideal in the projective variables, with arbitrary
coefficients on the base. -/
def cone_ideal (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I

/-- Projecting a product with a linear form decreases the required
degree of the other factor by one. -/
theorem linear_component (hh : h.IsHomogeneous 1) (p : MvPolynomial σ R) (n : ℕ) :
    homogeneousComponent (n+1) (h * p) = h * homogeneousComponent n p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have hm := isHomogeneous_monomial (σ := σ) c (show d.degree = d.degree from rfl)
    rw [homogeneousComponent_of_mem (hh.mul hm),homogeneousComponent_of_mem hm]
    simp only [Nat.add_comm 1, Nat.add_right_cancel_iff, mul_ite, mul_zero]
  | add p q hp hq =>
    rw [mul_add,map_add,hp,hq,map_add,mul_add]

theorem base_component {q : MvPolynomial σ R} (hq : q ∈ m.map C) (n : ℕ) :
    homogeneousComponent n q ∈ m • homogeneousSubmodule σ R n := by
  have hm : q ∈ m • (⊤ : Submodule R (MvPolynomial σ R)) := by
    rw [Ideal.smul_top_eq_map]
    exact hq
  suffices m • (⊤ : Submodule R (MvPolynomial σ R)) ≤
      (m • homogeneousSubmodule σ R n).comap (homogeneousComponent n) from this hm
  apply Submodule.smul_le.mpr
  intro x hx y _
  rw [Submodule.mem_comap,map_smul]
  exact Submodule.smul_mem_smul hx (homogeneousComponent_mem n y)

end BMSZ.Orbit.Eigenflag
