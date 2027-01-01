import CombUnipotent.CountingProof.HOneRowRead
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The inverse prescribes all slices simultaneously. -/
theorem cosetSlice_rows_inverse (e : C × H ≃ G) (w : C → H → ℂ) (a : C) :
    cosetSlice e ((cosetRows e).symm w) a = w a := by
  rw [← cosetRows_apply]
  exact congrFun ((cosetRows e).apply_symm_apply w) a

end BMSZ.Counting.Hecke
