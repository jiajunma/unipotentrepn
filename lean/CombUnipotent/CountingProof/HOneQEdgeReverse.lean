import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneWArrow
import CombUnipotent.CountingProof.HOneQColumnEdge
import CombUnipotent.CountingProof.HOneWTranspose

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The edge relations in the two bases. -/
theorem transpose_edges [Fintype W] {b : W} (hb : cs.IsLongest b) (i j : W) :
    Wall.edge (doubleAction W) (simpleBasis cs hb) i j ↔
      Wall.edge (doubleAction W) (columnBasis cs) j i := by
  rw [simple_edge_iff cs hb, column_edge_iff cs]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p⁻¹, ?_⟩
    rw [← simple_entry_transpose cs hb p i j]
    exact hp
  · rintro ⟨p, hp⟩
    refine ⟨p⁻¹, ?_⟩
    rw [simple_entry_transpose cs hb p⁻¹ i j, inv_inv]
    exact hp

end BMSZ.Counting.Hecke
