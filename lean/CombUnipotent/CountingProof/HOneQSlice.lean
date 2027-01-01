import CombUnipotent.CountingProof.HeckeComponentAction
import CombUnipotent.CountingProof.HOneQRoot
import CombUnipotent.CountingProof.HOneQRange
import CombUnipotent.CountingProof.HOneQEntry

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- Realization as a slice of the based representation. -/
theorem component_slice [Fintype I] : ∃ D : Wall.Slice (id : G → G) ρ (componentAction ρ d o) d (Pi.basisFun ℂ (Component ρ d o)), D.embedding = componentIncl ρ d o ∧ D.embedding D.origin = o := by
  refine ⟨{ embedding := componentIncl ρ d o
            origin := ⟨o, component_self ρ d o⟩
            indices := componentIncl_range ρ d o
            simple := ?_ }, rfl, rfl⟩
  intro g j k
  exact (componentAction_entry ρ d o g j k).symm

end BMSZ.Counting.Hecke
