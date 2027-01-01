import CombUnipotent.CountingProof.HeckeComponent
import CombUnipotent.CountingProof.HOneQInside

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- No contribution from a vertex outside the component. -/
theorem component_outside (g h : G) (j k : Component ρ d o) (i : I)
    (hi : i ∉ Wall.cell ρ d o) :
    basedEntry ρ d h j.val i * basedEntry ρ d g i k.val = 0 := by
  by_contra hne
  exact hi (component_intermediate ρ d o g h j k i
    (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))

end BMSZ.Counting.Hecke
