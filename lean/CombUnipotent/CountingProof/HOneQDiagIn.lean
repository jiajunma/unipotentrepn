import CombUnipotent.CountingProof.HeckeComponentAction

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- A retained diagonal entry. -/
theorem componentDiagonal_inside [Fintype I] (g : G) (i : I) (hi : i ∈ Wall.cell ρ d o) : componentDiagonal ρ d o g i = basedEntry ρ d g i i := by
  unfold componentDiagonal
  exact if_pos hi

end BMSZ.Counting.Hecke
