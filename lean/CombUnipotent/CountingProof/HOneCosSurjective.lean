import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- All slices can be prescribed independently. -/
theorem cosetSlice_surjective (e : C × H ≃ G) (w : C → H → ℂ) : ∃ v : G → ℂ, ∀ c, cosetSlice e v c = w c := by
  refine ⟨fun x => w (e.symm x).1 (e.symm x).2, ?_⟩
  intro c
  funext x
  simp only [cosetSlice, Equiv.symm_apply_apply]

end BMSZ.Counting.Hecke
