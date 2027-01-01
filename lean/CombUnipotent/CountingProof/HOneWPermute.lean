import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWDual
import CombUnipotent.CountingProof.HOneWTwo
import CombUnipotent.CountingProof.HOneDTranslate

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The translated dual column. -/
theorem complexDual_translate {b : W} (hb : cs.IsLongest b) (j x : W) :
    complexDual cs b (b * j) (b * x) =
      complexSign cs j * complexSign cs x * complexColumn cs j x := by
  rw [complexDual_apply cs b (b * j) (b * x), complexSign_translate cs b j x,
    longest_twice cs hb j, longest_twice cs hb x]

end BMSZ.Counting.Hecke
