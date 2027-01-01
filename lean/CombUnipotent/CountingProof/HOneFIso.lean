import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFMean

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Changing the test by an intertwining equivalence. -/
theorem cellMultiplicity_iso [Fintype W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] (d : Basis W ℂ (W → ℂ)) (o : W) (X : Representation ℂ W V) (Y : Representation ℂ W U) (h : X.Equiv Y) : cellMultiplicity d o X = cellMultiplicity d o Y := by
  apply Nat.cast_injective (R := ℂ)
  rw [cellMultiplicity_mean, cellMultiplicity_mean]
  apply congrArg mean
  funext g
  rw [Representation.char_iso h]

end BMSZ.Counting.Hecke
