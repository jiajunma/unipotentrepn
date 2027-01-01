import CombUnipotent.CountingProof.HOneRiseIff
import CombUnipotent.CountingProof.HOneRiseForwardSet
import CombUnipotent.CountingProof.HOneRiseReverseSet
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

/-- The complementary map in the opposite direction also transports the whole collection. -/
theorem dual_collection_inverse [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b)
    (hb' : cs'.IsLongest (e b)) (o : W) :
    dualIndices f.symm '' ascentCollection cs hb o = ascentCollection cs' hb' (e (b * o)) := by
  ext Z
  constructor
  · rintro ⟨Y, hY, rfl⟩
    apply (dual_ascent_collection cs cs' e f hs hb hb' o (dualIndices f.symm Y)).mpr
    rw [dualIndices_forward f Y]
    exact hY
  · intro hZ
    refine ⟨dualIndices f Z, ?_, dualIndices_reverse f Z⟩
    exact (dual_ascent_collection cs cs' e f hs hb hb' o Z).mp hZ

end BMSZ.Counting.Hecke
