import CombUnipotent.CountingProof.HOneRowExtend
import CombUnipotent.CountingProof.HOneCosExt
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Any collection of slices comes from exactly one ambient function. -/
theorem cosetSlice_exists_unique (e : C × H ≃ G) (w : C → H → ℂ) : ∃! v : G → ℂ, ∀ a : C, cosetSlice e v a = w a := by
  refine ⟨(cosetRows e).symm w, fun a => cosetSlice_rows_inverse e w a, ?_⟩
  intro y hy
  apply cosetSlice_ext e
  intro a
  exact (hy a).trans (cosetSlice_rows_inverse e w a).symm

end BMSZ.Counting.Hecke
