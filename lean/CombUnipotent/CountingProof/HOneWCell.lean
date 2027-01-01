import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWBoth

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Translation of the actual double cells. -/
theorem longest_double_iff [Fintype W] {b : W} (hb : cs.IsLongest b) (i j : W) : j ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) i ↔ b * j ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) (b * i) := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [longest_both_iff cs hb i j, longest_both_iff cs hb j i]
  exact and_comm

end BMSZ.Counting.Hecke
