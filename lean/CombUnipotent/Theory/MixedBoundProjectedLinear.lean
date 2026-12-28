import CombUnipotent.Theory.MixedBoundProjectedIdeal

/-! # Linear coordinates on the symbol quotient of the enveloping filtration -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R)


def generator : Coordinate B.V →ₗ[ℂ] ↥(B.V ^ 1 : Submodule ℂ R) :=
  (B.V.subtype.comp (coordinates B).choose).codRestrict _ (by
    intro a
    rw [pow_one]
    exact ((coordinates B).choose a).prop)

theorem observed_variable (a : Coordinate B.V) :
    observed B I (MvPolynomial.X a) = principal B I 1 (generator B a) := by
  have h := (filtration B).term_act 1 (identity_term B) a
  have he : (⟨_,(filtration B).step a 1 _ (identity_term B).prop⟩ :
      (filtration B).space 2) = generator B a := by
    apply Subtype.ext
    exact mul_one _
  rw [he] at h
  exact congrArg ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ h.symm

/-- Every support point on the redundant family of variables is linear. -/
def functional (y : Coordinate B.V → ℂ) (h : y ∈ zeroes B I) :
    Coordinate B.V →ₗ[ℂ] ℂ where
  toFun := y
  map_add' a b := by
    have he : observed B I (X (a+b) - (X a + X b)) = 0 := by
      rw [map_sub,map_add,observed_variable,observed_variable,observed_variable,
        map_add,map_add,sub_self]
    simpa only [map_sub,map_add,eval_X,sub_eq_zero] using h _ he
  map_smul' c a := by
    have he : observed B I (X (c • a) - C c * X a) = 0 := by
      rw [← smul_eq_C_mul,map_sub,map_smul,observed_variable,observed_variable,
        map_smul,map_smul,sub_self]
    simpa only [RingHom.id_apply,map_sub,map_mul,eval_X,eval_C,smul_eq_mul,sub_eq_zero] using h _ he

end BMSZ.Theory.MixedBound
