import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFMean
import CombUnipotent.CountingProof.HOneFIntegrand

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Twisting the intertwiner spaces on translated cells. -/
theorem longest_cell_multiplicity [Fintype W] {b : W} (hb : cs.IsLongest b) [FiniteDimensional ℂ V] (o : W) (X : Representation ℂ W V) : cellMultiplicity (simpleBasis cs hb) (b * o) (twist (lengthCharacter cs) X) = cellMultiplicity (simpleBasis cs hb) o X := by
  apply Nat.cast_injective (R := ℂ)
  rw [cellMultiplicity_mean, cellMultiplicity_mean]
  apply congrArg mean
  funext g
  exact translated_intertwiner_term cs hb o X g

end BMSZ.Counting.Hecke
