import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOneFMult
import CombUnipotent.CountingProof.HOneFIso

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Right multiplicities in the project resolution. -/
theorem resolution_sign_multiplicity [Fintype W] {b : W} (hb : cs.IsLongest b) {L : Type} [Fintype L] (S : Resolution W L) (o : W) (l k : L) (h : (S.action k).Equiv (twist (lengthCharacter cs) (S.action l))) : S.mult (rightCell (simpleBasis cs hb) (b * o)) k = S.mult (rightCell (simpleBasis cs hb) o) l := by
  rw [cellMultiplicity_resolution S (simpleBasis cs hb) (b * o) k,
    cellMultiplicity_resolution S (simpleBasis cs hb) o l,
    cellMultiplicity_iso (simpleBasis cs hb) (b * o) (S.action k)
      (twist (lengthCharacter cs) (S.action l)) h]
  exact longest_cell_multiplicity cs hb o (S.action l)

end BMSZ.Counting.Hecke
