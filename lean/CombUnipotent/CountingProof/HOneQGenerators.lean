import CombUnipotent.CountingProof.HeckeComponentAction

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The identity map generates the group. -/
theorem identity_generates : Subgroup.closure (Set.range (id : G → G)) = ⊤ := by
  rw [Set.range_id, Subgroup.closure_univ]

end BMSZ.Counting.Hecke
