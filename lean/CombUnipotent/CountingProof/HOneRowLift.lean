import CombUnipotent.CountingProof.HOneRowExtend
import CombUnipotent.CountingProof.HOneRowBackward
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The inverse of a prescribed family lies in the preimage span. -/
theorem cosetRows_basal_inverse [Fintype C] [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) (I : Set H) (w : C → H → ℂ) (hw : w ∈ Submodule.pi Set.univ (fun _ : C => Wall.basal d I)) : (cosetRows e).symm w ∈ Wall.basal (cosetBasis e d) (Prod.snd ⁻¹' I) := by
  apply coset_basal_of_slices e d I
  intro a
  rw [cosetSlice_rows_inverse e w a]
  exact (Submodule.mem_pi.mp hw) a (Set.mem_univ a)

end BMSZ.Counting.Hecke
