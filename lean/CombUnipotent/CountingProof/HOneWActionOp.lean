import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWAction

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Evaluation of the chosen action. -/
theorem doubleAction_apply (p : W × W) : doubleAction W p = regularOperator p := by
  unfold doubleAction
  exact Classical.choose_spec (regular_action_exists W) p

end BMSZ.Counting.Hecke
