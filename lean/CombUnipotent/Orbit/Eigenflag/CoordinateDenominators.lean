import CombUnipotent.Orbit.Eigenflag.ClearingIdeal
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Surjectivity from powers clearing the polynomial generators -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {R A : Type*} [CommRing R] [CommRing A]
  {f : R →+* A} {r s : R} {a b : A}

/-- Extend elementwise denominators from polynomial generators to
the entire algebra. The exponent is allowed to depend on the element. -/
theorem away_surjective_of_coordinates [Algebra R A] {σ : Type*}
    (g : MvPolynomial σ R →ₐ[R] A) (hg : Function.Surjective g)
    (h : ∀ i, ∃ t n, algebraMap R A t = algebraMap R A s ^ n * g (X i)) :
    Function.Surjective (Localization.awayMap (algebraMap R A) s) := by
  apply Localization.awayMap_surjective_iff.mpr
  intro a
  obtain ⟨p,rfl⟩ := hg a
  let f := algebraMap R A
  change ∃ t n, f t = f s ^ n * g p
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨c,0,by rw [pow_zero,one_mul]; exact (g.commutes c).symm⟩
  | add p q hp hq =>
    obtain ⟨u,m,hu⟩ := hp
    obtain ⟨v,n,hv⟩ := hq
    exact ⟨s^n*u+s^m*v,m+n,by rw [map_add,map_mul,map_mul,map_pow,map_pow,hu,hv,
      map_add,pow_add,mul_add,mul_left_comm (f s ^ n),mul_assoc,mul_assoc]⟩
  | mul_X p i hp =>
    obtain ⟨u,m,hu⟩ := hp
    obtain ⟨v,n,hv⟩ := h i
    refine ⟨u*v,m+n,?_⟩
    change f v = f s ^ n * g (X i) at hv
    rw [map_mul,hu,hv,pow_add,map_mul,mul_mul_mul_comm]

/-- Surjectivity after restriction to a principal open. -/
abbrev onto_away (f : R →+* A) (s : R) :=
  Function.Surjective (Localization.awayMap f s)

theorem slice_away_of_coordinates {σ : Type*} (J : Ideal (MvPolynomial σ R))
    (h : ∀ i, ∃ t n, algebraMap R (MvPolynomial σ R ⧸ J) t =
      algebraMap R (MvPolynomial σ R ⧸ J) s ^ n * Ideal.Quotient.mk J (X i)) :
    onto_away (algebraMap R (MvPolynomial σ R ⧸ J)) s :=
  away_surjective_of_coordinates (Ideal.Quotient.mkₐ R J)
    (Ideal.Quotient.mkₐ_surjective R J) h

end BMSZ.Orbit.Eigenflag
