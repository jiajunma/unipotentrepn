import CombUnipotent.CountingProof.HOneQExists
import CombUnipotent.Continuation.Blocks

/-! # The representation on the quotient by the other reachable components -/

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I) [Fintype I]

/-- The representation on the component, characterized by its entries. -/
def componentAction : Representation ℂ G (Component ρ d o → ℂ) :=
  Classical.choose (component_action_exists ρ d o)

/-- Extend each diagonal coefficient by zero outside the component. -/
def componentDiagonal (g : G) (i : I) : ℂ :=
  if i ∈ Wall.cell ρ d o then basedEntry ρ d g i i else 0

end BMSZ.Counting.Hecke
