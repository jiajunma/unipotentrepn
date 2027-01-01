import CombUnipotent.CountingProof.HeckeComponentAction
import CombUnipotent.CountingProof.HOneQEntry

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- Character of the action on a single component. -/
theorem componentAction_trace [Fintype I] (g : G) :
    (componentAction ρ d o).character g =
      ∑ j : Component ρ d o, basedEntry ρ d g j.val j.val := by
  rw [trace_on_basis (componentAction ρ d o) (Pi.basisFun ℂ (Component ρ d o)) g]
  apply Finset.sum_congr rfl
  intro j _
  exact componentAction_entry ρ d o g j j

end BMSZ.Counting.Hecke
