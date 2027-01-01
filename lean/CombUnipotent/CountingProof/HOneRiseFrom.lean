import CombUnipotent.CountingProof.HOneRiseCell
import CombUnipotent.CountingProof.HOneRiseComplement
import CombUnipotent.CountingProof.HOneRiseInjective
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

/-- The complementary condition supplies a target vertex. -/
theorem dual_collection_to_target [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o : W) (Z : Set B') (hz : dualIndices f Z ∈ ascentCollection cs hb o) : Z ∈ ascentCollection cs' hb' (e (b * o)) := by
  change dualIndices f Z ∈ increasingSet cs '' regularCell (simpleBasis cs hb) o at hz
  change Z ∈ increasingSet cs' '' regularCell (simpleBasis cs' hb') (e (b * o))
  rcases hz with ⟨x, hx, hxeq⟩
  refine ⟨e (b * x), (dual_indices_cell cs cs' e f hs hb hb' o x).mp hx, ?_⟩
  refine dualIndices_injective f ?_
  rw [dual_increasing_set cs cs' e f hs hb x]
  exact hxeq

end BMSZ.Counting.Hecke
