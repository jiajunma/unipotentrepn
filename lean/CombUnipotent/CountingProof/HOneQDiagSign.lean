import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneWTwist
import CombUnipotent.CountingProof.HOneWSquare
import CombUnipotent.CountingProof.HOneQSignOne
import CombUnipotent.CountingProof.HOneQChange
import CombUnipotent.CountingProof.HOneDTranslate

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Sign in the reindexed right diagonal. -/
theorem translated_regular_entry [Fintype W] {b : W} (hb : cs.IsLongest b) (g i : W) :
    regularEntry (simpleBasis cs hb) (1, g) (b * i) (b * i) =
      complexSign cs g * regularEntry (columnBasis cs) (1, g) i i := by
  rw [simple_entry_twist cs hb (1, g) (b * i) (b * i)]
  simp only [Prod.fst, Prod.snd, complexSign_square cs, complexSign_one cs, one_mul,
    changeLeft_right cs hb, longest_twice cs hb]

end BMSZ.Counting.Hecke
