import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFMult
import CombUnipotent.CountingProof.HOneFMove
import CombUnipotent.CountingProof.HOneWBoth

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Length sign reverses the order of actual right constituents. -/
theorem sign_constituent_order [Fintype W] {b : W} (hb : cs.IsLongest b)
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]
    (X : Representation ℂ W V) (Y : Representation ℂ W U) :
    ConstituentOrder (simpleBasis cs hb) X Y ↔
      ConstituentOrder (simpleBasis cs hb) (twist (lengthCharacter cs) Y) (twist (lengthCharacter cs) X) := by
  unfold ConstituentOrder
  constructor
  · rintro ⟨i, j, hXi, hYj, hij⟩
    refine ⟨b * j, b * i, ?_, ?_, (longest_both_iff cs hb i j).mp hij⟩
    · rw [longest_cell_multiplicity cs hb j Y]
      exact hYj
    · rw [longest_cell_multiplicity cs hb i X]
      exact hXi
  · rintro ⟨k, l, hkY, hlX, hkl⟩
    refine ⟨b * l, b * k, ?_, ?_, (longest_both_iff cs hb k l).mp hkl⟩
    · rw [← sign_cell_multiplicity cs hb l X]
      exact hlX
    · rw [← sign_cell_multiplicity cs hb k Y]
      exact hkY

end BMSZ.Counting.Hecke
