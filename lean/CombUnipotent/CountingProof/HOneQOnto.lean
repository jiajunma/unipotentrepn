import CombUnipotent.CountingProof.HeckeComponentAction
import CombUnipotent.CountingProof.HOneQSlice
import CombUnipotent.CountingProof.HOneQGenerators

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The surjective quotient of the principal span. -/
theorem component_quotient [Fintype I] [Finite G] : ∃ D : Wall.Slice (id : G → G) ρ (componentAction ρ d o) d (Pi.basisFun ℂ (Component ρ d o)), D.embedding = componentIncl ρ d o ∧ D.embedding D.origin = o ∧ Function.Surjective (D.quot (identity_generates (G := G))) := by
  obtain ⟨D, h1, h2⟩ := component_slice ρ d o
  exact ⟨D, h1, h2, D.onto (identity_generates (G := G))⟩

end BMSZ.Counting.Hecke
