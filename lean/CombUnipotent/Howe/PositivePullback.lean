import CombUnipotent.Howe.PositiveActual

/-! # The form on the original algebraic lift in JAMS Theorem 10.9 -/

noncomputable section
namespace BMSZ.AC.PositiveQuotient
open scoped ComplexConjugate

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Pull back the given form along the actual linear map, including a possible kernel. -/
def pullForm (p : X →ₗ[ℂ] Y) (C : Analysis.Positive.Form Y) :
    Analysis.Positive.Form X :=
  ((C.comp p).flip.comp p).flip

end BMSZ.AC.PositiveQuotient
