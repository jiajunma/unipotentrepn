import CombUnipotent.CountingProof.HeckeCells

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Evaluation of the two regular actions. -/
theorem regularOperator_apply (p : W × W) (f : W → ℂ) (x : W) : regularOperator p f x = f (p.1⁻¹ * x * p.2) := by
  rfl

end BMSZ.Counting.Hecke
