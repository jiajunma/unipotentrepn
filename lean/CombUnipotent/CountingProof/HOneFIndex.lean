import CombUnipotent.CountingProof.HeckeRightType

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Resolution multiplicity agrees with the actual right type. -/
theorem cellMultiplicity_resolution [Fintype W] {L : Type} [Fintype L] (S : Resolution W L) (d : Basis W ℂ (W → ℂ)) (o : W) (l : L) :
    S.mult (rightCell d o) l = cellMultiplicity d o (S.action l) := by
  rfl

end BMSZ.Counting.Hecke
