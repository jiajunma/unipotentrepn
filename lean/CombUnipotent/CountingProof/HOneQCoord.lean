import CombUnipotent.CountingProof.HeckeComponent
import CombUnipotent.CountingProof.HOneQBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- An operator on a coordinate vector at one entry. -/
theorem componentOperator_entry [Fintype I] (g : G) (j k : Component ρ d o) :
    componentOperator ρ d o g ((Pi.basisFun ℂ (Component ρ d o)) j) k =
      basedEntry ρ d g j.val k.val := by
  rw [componentOperator_basis ρ d o g j]

end BMSZ.Counting.Hecke
