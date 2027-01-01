import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneFTermReal
import CombUnipotent.CountingProof.HOneWCEntry

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Every signed regular matrix coefficient is real. -/
theorem star_simple_entry [Fintype W] {b : W} (hb : cs.IsLongest b) (p : W × W) (i j : W) :
    star (regularEntry (simpleBasis cs hb) p i j) = regularEntry (simpleBasis cs hb) p i j := by
  rw [simple_entry cs hb p i j]
  unfold columnDot
  rw [star_sum]
  exact Finset.sum_congr rfl fun x _ => star_paired_term cs b p i j x

end BMSZ.Counting.Hecke
