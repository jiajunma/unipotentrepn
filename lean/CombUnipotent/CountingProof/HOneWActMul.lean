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

/-- Multiplication in the product action. -/
theorem regularOperator_mul (p q : W × W) : regularOperator (p * q) = regularOperator p * regularOperator q := by
  apply LinearMap.ext
  intro f
  funext x
  change regularOperator (p * q) f x = regularOperator p (regularOperator q f) x
  simp only [regularOperator_apply]
  congr 1
  simp [Prod.fst_mul, Prod.snd_mul, mul_inv_rev, mul_assoc]

end BMSZ.Counting.Hecke
