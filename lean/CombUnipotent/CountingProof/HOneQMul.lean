import CombUnipotent.CountingProof.HeckeComponent
import CombUnipotent.CountingProof.HOneQCoord
import CombUnipotent.CountingProof.HOneQApply
import CombUnipotent.CountingProof.HOneQCompress

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- Composition of the component operators. -/
theorem componentOperator_mul [Fintype I] (g h : G) :
    componentOperator ρ d o (g * h) =
      componentOperator ρ d o g * componentOperator ρ d o h := by
  apply (Pi.basisFun ℂ (Component ρ d o)).ext
  intro j
  funext k
  change componentOperator ρ d o (g * h)
      (Pi.basisFun ℂ (Component ρ d o) j) k =
    componentOperator ρ d o g
      (componentOperator ρ d o h (Pi.basisFun ℂ (Component ρ d o) j)) k
  rw [componentOperator_entry, componentOperator_apply]
  simp only [componentOperator_entry]
  exact component_product ρ d o g h j k

end BMSZ.Counting.Hecke
