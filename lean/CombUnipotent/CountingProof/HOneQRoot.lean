import CombUnipotent.CountingProof.HeckeComponentAction

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The origin belongs to its component. -/
theorem component_self : o ∈ Wall.cell ρ d o := by
  exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

end BMSZ.Counting.Hecke
