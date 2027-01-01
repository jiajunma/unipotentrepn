import CombUnipotent.CountingProof.HeckeComponentAction
import CombUnipotent.CountingProof.HOneQTrace
import CombUnipotent.CountingProof.HOneQDiagIn
import CombUnipotent.CountingProof.HOneQDiagOut
import CombUnipotent.CountingProof.HOneQReduce

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The quotient character as a sum on the ambient indices. -/
theorem componentAction_character [Fintype I] (g : G) : (componentAction ρ d o).character g = ∑ i : I, componentDiagonal ρ d o g i := by
  rw [componentAction_trace ρ d o g]
  rw [← component_sum ρ d o (componentDiagonal ρ d o g) (componentDiagonal_outside ρ d o g)]
  exact Finset.sum_congr rfl fun j _ =>
    (componentDiagonal_inside ρ d o g j.val j.property).symm

end BMSZ.Counting.Hecke
