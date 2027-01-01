import CombUnipotent.CountingProof.HeckeComponentAction
import CombUnipotent.CountingProof.HOneQExists

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The component action on each group element. -/
theorem componentAction_eq [Fintype I] (g : G) : componentAction ρ d o g = componentOperator ρ d o g := by
  exact Classical.choose_spec (component_action_exists ρ d o) g

end BMSZ.Counting.Hecke
