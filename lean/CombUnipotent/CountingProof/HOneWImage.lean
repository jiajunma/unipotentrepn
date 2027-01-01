import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWCell
import CombUnipotent.CountingProof.HOneDTranslate

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Image of the double cell as a set. -/
theorem longest_double_image [Fintype W] {b : W} (hb : cs.IsLongest b) (i : W) :
    (fun x => b * x) ''
        Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W))
          (simpleBasis cs hb) i =
      Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W))
        (simpleBasis cs hb) (b * i) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (longest_double_iff cs hb i x).mp hx
  · intro hy
    refine ⟨b * y, ?_, longest_twice cs hb y⟩
    apply (longest_double_iff cs hb i (b * y)).mpr
    rw [longest_twice cs hb y]
    exact hy

end BMSZ.Counting.Hecke
