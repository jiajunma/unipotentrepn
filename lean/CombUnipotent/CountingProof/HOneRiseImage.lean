import CombUnipotent.CountingProof.HOneRiseIff
import CombUnipotent.CountingProof.HOneRiseForwardSet
import CombUnipotent.CountingProof.HeckeDescents

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {L L' : Type}

/-- The inverse complementary map sends the full target collection onto the source collection. -/
theorem dual_collection_image [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b)
    (hb' : cs'.IsLongest (e b)) (o : W) :
    dualIndices f '' ascentCollection cs' hb' (e (b * o)) = ascentCollection cs hb o := by
  ext Y
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    exact (dual_ascent_collection cs cs' e f hs hb hb' o Z).mp hZ
  · intro hY
    refine ⟨dualIndices f.symm Y, ?_, dualIndices_forward f Y⟩
    apply (dual_ascent_collection cs cs' e f hs hb hb' o (dualIndices f.symm Y)).mpr
    rw [dualIndices_forward f Y]
    exact hY

end BMSZ.Counting.Hecke
