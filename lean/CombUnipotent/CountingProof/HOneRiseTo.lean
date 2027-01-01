import CombUnipotent.CountingProof.HOneRiseLift
import CombUnipotent.CountingProof.HOneRiseComplement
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

/-- A member of the target collection comes from the original collection. -/
theorem dual_collection_to_source [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o : W) (Z : Set B') (hz : Z ∈ ascentCollection cs' hb' (e (b * o))) : dualIndices f Z ∈ ascentCollection cs hb o := by
  change Z ∈ increasingSet cs' '' regularCell (simpleBasis cs' hb') (e (b * o)) at hz
  change dualIndices f Z ∈ increasingSet cs '' regularCell (simpleBasis cs hb) o
  rcases hz with ⟨y, hy, hZ⟩
  obtain ⟨x, hx, hxy⟩ := dual_cell_preimage cs cs' e f hs hb hb' o y hy
  refine ⟨x, hx, ?_⟩
  rw [← hZ, ← hxy]
  exact (dual_increasing_set cs cs' e f hs hb x).symm

end BMSZ.Counting.Hecke
