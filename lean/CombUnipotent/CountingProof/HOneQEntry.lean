import CombUnipotent.CountingProof.HeckeComponentAction
import CombUnipotent.CountingProof.HOneQAction
import CombUnipotent.CountingProof.HOneQCoord

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- All entries agree inside the component. -/
theorem componentAction_entry [Fintype I] (g : G) (j k : Component ρ d o) :
    (Pi.basisFun ℂ (Component ρ d o)).repr
        (componentAction ρ d o g ((Pi.basisFun ℂ (Component ρ d o)) j)) k =
      basedEntry ρ d g j.val k.val := by
  rw [Pi.basisFun_repr, componentAction_eq ρ d o g, componentOperator_entry]

end BMSZ.Counting.Hecke
