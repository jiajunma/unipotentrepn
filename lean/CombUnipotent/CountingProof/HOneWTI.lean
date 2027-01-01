import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWIndependent
import CombUnipotent.CountingProof.HOneExist
import CombUnipotent.CountingProof.HOneWComplex

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Independence of specialized canonical columns. -/
theorem complexColumn_independent [Fintype W] :
    LinearIndependent ℂ (complexColumn cs) := by
  obtain ⟨b, hb⟩ := exists_longest cs
  apply columnDot_independent (complexDual cs b) (complexColumn cs)
  intro i j
  exact complex_pairing cs hb j i

end BMSZ.Counting.Hecke
