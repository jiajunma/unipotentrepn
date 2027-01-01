import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWIndependent
import CombUnipotent.CountingProof.HOneWOther

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Independence of signed dual columns. -/
theorem complexDual_independent [Fintype W] {b : W} (hb : cs.IsLongest b) : LinearIndependent ℂ (complexDual cs b) := by
  apply columnDot_independent (complexColumn cs) (complexDual cs b)
  intro i j
  exact complex_pairing_rev cs hb j i

end BMSZ.Counting.Hecke
