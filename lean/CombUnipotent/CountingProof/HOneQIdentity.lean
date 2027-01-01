import CombUnipotent.CountingProof.HeckeComponent

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The identity matrix of a based action. -/
theorem basedEntry_one (i j : I) : basedEntry ρ d 1 i j = if i = j then 1 else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp [basedEntry, ρ.map_one]
  · simp [basedEntry, ρ.map_one, h, Ne.symm h]

end BMSZ.Counting.Hecke
