import CombUnipotent.CountingProof.HeckeComponentAction
import CombUnipotent.CountingProof.HOneQIncl

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- Projection reads the original coordinates on the component. -/
theorem component_project [Fintype I] (x : V) (j : Component ρ d o) :
    Wall.extract d (Pi.basisFun ℂ (Component ρ d o)) (componentIncl ρ d o) x j =
      d.repr x j.val := by
  have h := Wall.extract_coord (b := d) (c := Pi.basisFun ℂ (Component ρ d o))
    (componentIncl ρ d o) j x
  rw [Pi.basisFun_repr] at h
  exact h

end BMSZ.Counting.Hecke
