import CombUnipotent.Theory.MixedBoundHilbertCumulative

/-! # The actual action of polynomial symbols on the graded quotient -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) (n : ℕ)


def operate (p : Poly B.V) : Module.End ℂ (GradedQuotient B I) :=
  ((graded_ideal B I.asIdeal).restrictScalars ℂ).mapQ
    ((graded_ideal B I.asIdeal).restrictScalars ℂ)
    (DistribSMul.toLinearMap ℂ (filtration B).Gr p) (fun _ hz ↦
      (graded_ideal B I.asIdeal).smul_mem p hz)

def observed : Poly B.V →ₗ[ℂ] GradedQuotient B I where
  toFun p := ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ (p • identity_symbol B)
  map_add' p q := by rw [add_smul,map_add]
  map_smul' c p := by rw [smul_assoc,map_smul]; rfl

theorem observed_mul (p q : Poly B.V) :
    observed B I (p*q) = operate B I p (observed B I q) := by
  change ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ ((p*q) • identity_symbol B) =
    ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ (p • q • identity_symbol B)
  rw [mul_smul]

theorem raises (a : Coordinate B.V) (x : (B.V ^ n : Submodule ℂ R)) :
    operate B I (MvPolynomial.X a) (principal B I n x) ∈ principal_space B I (n+1) := by
  let y : (filtration B).space (n+1) := x
  refine ⟨⟨_,(filtration B).step a _ _ y.prop⟩,?_⟩
  exact congrArg ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ
    ((filtration B).term_act _ y a)

end BMSZ.Theory.MixedBound
