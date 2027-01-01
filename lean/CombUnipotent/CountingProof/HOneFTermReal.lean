import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneFColumn
import CombUnipotent.CountingProof.HOneFDual
import CombUnipotent.CountingProof.HOneWAct

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Each summand in the paired regular coefficient is real. -/
theorem star_paired_term (b : W) (p : W × W) (i j x : W) : star (complexColumn cs j x * regularOperator p (complexDual cs b i) x) = complexColumn cs j x * regularOperator p (complexDual cs b i) x := by
  rw [regularOperator_apply, star_mul, star_complexColumn cs, star_complexDual cs]
  exact mul_comm _ _

end BMSZ.Counting.Hecke
