import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWReach

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The sign reversal of two-sided reachability. -/
theorem longest_both_iff [Fintype W] {b : W} (hb : cs.IsLongest b) (i j : W) : Wall.both (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) i j ↔ Wall.both (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) (b * j) (b * i) := by
  rw [Wall.mixed (doubleAction W) (c := simpleBasis cs hb) i j,
    Wall.mixed (doubleAction W) (c := simpleBasis cs hb) (b * j) (b * i)]
  exact longest_reach_iff cs hb i j

end BMSZ.Counting.Hecke
