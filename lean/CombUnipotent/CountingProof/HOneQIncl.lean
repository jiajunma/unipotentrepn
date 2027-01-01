import CombUnipotent.CountingProof.HeckeComponentAction

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The component inclusion on an index. -/
theorem componentIncl_apply (j : Component ρ d o) : componentIncl ρ d o j = j.val := by
  rfl

end BMSZ.Counting.Hecke
