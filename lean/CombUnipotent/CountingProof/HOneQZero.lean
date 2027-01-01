import CombUnipotent.CountingProof.HeckeComponentAction
import CombUnipotent.CountingProof.HOneQProject

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- Zero projection is equivalent to vanishing at retained indices. -/
theorem component_project_zero [Fintype I] (x : V) :
    Wall.extract d (Pi.basisFun ℂ (Component ρ d o)) (componentIncl ρ d o) x = 0 ↔
      ∀ i ∈ Wall.cell ρ d o, d.repr x i = 0 := by
  constructor
  · intro h i hi
    calc
      d.repr x i =
          Wall.extract d (Pi.basisFun ℂ (Component ρ d o))
            (componentIncl ρ d o) x ⟨i, hi⟩ :=
        (component_project ρ d o x ⟨i, hi⟩).symm
      _ = 0 := by
        rw [h]
        rfl
  · intro h
    funext j
    rw [component_project ρ d o x j]
    exact h j.val j.property

end BMSZ.Counting.Hecke
