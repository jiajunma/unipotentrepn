import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWArrow
import CombUnipotent.CountingProof.HOneWNonzero

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Reverse an edge by the longest element. -/
theorem longest_edge [Fintype W] {b : W} (hb : cs.IsLongest b) (i j : W)
    (h : Wall.edge (doubleAction W) (simpleBasis cs hb) i j) :
    Wall.edge (doubleAction W) (simpleBasis cs hb) (b * j) (b * i) := by
  rw [simple_edge_iff cs hb]
  obtain ⟨p, hp⟩ := (simple_edge_iff cs hb i j).mp h
  exact ⟨(changeLeft b p)⁻¹, (simple_entry_ne cs hb p i j).mp hp⟩

end BMSZ.Counting.Hecke
