import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- At least one coset occurs. -/
theorem ambient_copy_nonempty (e : C × H ≃ G) : Nonempty C := by exact ⟨(e.symm 1).1⟩

end BMSZ.Counting.Hecke
