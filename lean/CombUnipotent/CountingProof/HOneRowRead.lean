import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Coordinates read a slice at each copy. -/
theorem cosetRows_apply (e : C × H ≃ G) (v : G → ℂ) (a : C) :
    cosetRows e v a = cosetSlice e v a := by
  rfl

end BMSZ.Counting.Hecke
