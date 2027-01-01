import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWAct

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The identity operator. -/
theorem regularOperator_one : regularOperator (1 : W × W) = 1 := by
  apply LinearMap.ext
  intro f
  funext x
  rw [regularOperator_apply]
  change f ((1 : W)⁻¹ * x * (1 : W)) = f x
  simp only [inv_one, one_mul, mul_one]

end BMSZ.Counting.Hecke
