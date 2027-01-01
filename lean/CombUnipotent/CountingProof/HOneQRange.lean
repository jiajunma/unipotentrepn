import CombUnipotent.CountingProof.HeckeComponentAction
import CombUnipotent.CountingProof.HOneQIncl

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- Range of the component inclusion. -/
theorem componentIncl_range : Set.range (componentIncl ρ d o) = Wall.cell ρ d o := by
  apply Set.ext
  intro i
  constructor
  · rintro ⟨j, rfl⟩
    exact j.property
  · intro hi
    exact ⟨⟨i, hi⟩, rfl⟩

end BMSZ.Counting.Hecke
