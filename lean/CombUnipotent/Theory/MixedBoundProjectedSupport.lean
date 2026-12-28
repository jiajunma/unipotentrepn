import CombUnipotent.Theory.MixedBoundHilbertBox

/-! # A coordinate projection of the actual graded support -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ} (a : Fin r → Coordinate B.V) (n : ℕ)


def zeroes : Set (Coordinate B.V → ℂ) :=
  {y | ∀ p, observed B I p = 0 → eval y p = 0}

/-- The image of the graded support on the given coordinates is
Zariski dense in the corresponding affine space. -/
def Dominant : Prop :=
  ∀ p : MvPolynomial (Fin r) ℂ, (∀ y ∈ zeroes B I, eval (y ∘ a) p = 0) → p = 0

def on_coordinates : MvPolynomial (Fin r) ℂ →ₗ[ℂ] GradedQuotient B I :=
  (observed B I).comp (rename a).toLinearMap

theorem independent (h : Dominant B I a) : Function.Injective (on_coordinates B I a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  apply h
  intro y hy
  rw [← eval_rename]
  exact hy _ hp

def exponent (v : Fin r → Fin (n+1)) :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (v i).val)

theorem exponent_injective :
    Function.Injective (exponent (r := r) n) := by
  intro v w e
  have h := Finsupp.equivFunOnFinite.symm.injective e
  exact funext fun i ↦ Fin.ext (congrFun h i)

theorem rename_monomial (v : Fin r → Fin (n+1)) :
    rename a (monomial (exponent n v) (1:ℂ)) = box B n a v := by
  rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    map_prod,box]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow,rename_X]; rfl

end BMSZ.Theory.MixedBound
