import CombUnipotent.CountingProof.HeckeGram

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- The action matrices are the usual matrices. -/
theorem actionMatrices_apply (ρ : Representation ℂ G V) (d : Basis I ℂ V) (g : G) :
    actionMatrices ρ d g = LinearMap.toMatrix d d (ρ g) := by
  rfl

end BMSZ.Counting.Hecke
