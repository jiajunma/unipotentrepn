import CombUnipotent.CountingProof.HOneRiseTo
import CombUnipotent.CountingProof.HOneRiseFrom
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

/-- The entire target collection is the complementary preimage of the source collection. -/
theorem dual_ascent_collection [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o : W) (Z : Set B') : Z ∈ ascentCollection cs' hb' (e (b * o)) ↔ dualIndices f Z ∈ ascentCollection cs hb o := by
  constructor
  · intro h
    exact dual_collection_to_source cs cs' e f hs hb hb' o Z h
  · intro h
    exact dual_collection_to_target cs cs' e f hs hb hb' o Z h

end BMSZ.Counting.Hecke
