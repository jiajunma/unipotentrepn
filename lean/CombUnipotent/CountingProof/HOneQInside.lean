import CombUnipotent.CountingProof.HeckeComponent

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- Two consecutive nonzero entries stay in the component. -/
theorem component_intermediate (g h : G) (j k : Component ρ d o) (i : I) (hh : basedEntry ρ d h j.val i ≠ 0) (hg : basedEntry ρ d g i k.val ≠ 0) : i ∈ Wall.cell ρ d o := by
  exact ⟨j.property.1.tail ⟨h, hh⟩, Relation.ReflTransGen.head ⟨g, hg⟩ k.property.2⟩

end BMSZ.Counting.Hecke
