import CombUnipotent.CountingProof.HeckeComponent
import CombUnipotent.CountingProof.HOneQOne
import CombUnipotent.CountingProof.HOneQMul

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The actual quotient action on a component. -/
theorem component_action_exists [Fintype I] : ∃ τ : Representation ℂ G (Component ρ d o → ℂ), ∀ g, τ g = componentOperator ρ d o g := by
  refine ⟨{ toFun := componentOperator ρ d o,
            map_one' := componentOperator_one ρ d o,
            map_mul' := componentOperator_mul ρ d o }, ?_⟩
  intro g
  rfl

end BMSZ.Counting.Hecke
