import CombUnipotent.CountingProof.HeckeComponentAction
import CombUnipotent.CountingProof.HOneQZero

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The kernel in the principal span. -/
theorem component_project_kernel [Fintype I] (x : V) (hx : x ∈ Wall.basal d {i | Wall.reach ρ d o i}) : Wall.extract d (Pi.basisFun ℂ (Component ρ d o)) (componentIncl ρ d o) x = 0 ↔ x ∈ Wall.basal d ({i | Wall.reach ρ d o i} \ Wall.cell ρ d o) := by
  rw [component_project_zero ρ d o]
  rw [Wall.in_basal d] at hx
  rw [Wall.in_basal d]
  constructor
  · intro h i hne
    refine ⟨hx i hne, ?_⟩
    intro hi
    exact hne (h i hi)
  · intro h i hi
    by_contra hne
    exact (h i hne).2 hi

end BMSZ.Counting.Hecke
