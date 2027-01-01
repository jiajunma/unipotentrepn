import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWBoth
import CombUnipotent.CountingProof.HOneExist

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The longest involution for every finite system. -/
theorem finite_longest_order [Fintype W] : ∃ (b : W) (hb : cs.IsLongest b), ∀ i j : W, Wall.both (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) i j ↔ Wall.both (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) (b * j) (b * i) := by
  obtain ⟨b, hb⟩ := exists_longest cs
  exact ⟨b, hb, fun i j => longest_both_iff cs hb i j⟩

end BMSZ.Counting.Hecke
