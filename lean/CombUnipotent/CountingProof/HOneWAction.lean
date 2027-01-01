import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWActOne
import CombUnipotent.CountingProof.HOneWActMul

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Existence of the regular product representation. -/
theorem regular_action_exists (W : Type) [Group W] : ∃ ρ : Representation ℂ (W × W) (W → ℂ), ∀ p, ρ p = regularOperator p := by
  refine ⟨{ toFun := regularOperator, map_one' := regularOperator_one, map_mul' := regularOperator_mul }, ?_⟩
  intro p
  rfl

end BMSZ.Counting.Hecke
