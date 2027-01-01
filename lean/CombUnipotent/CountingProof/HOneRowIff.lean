import CombUnipotent.CountingProof.HOneRowForward
import CombUnipotent.CountingProof.HOneRowBackward
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The full preimage span is characterized row by row. -/
theorem coset_basal_iff [Fintype C] [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) (I : Set H) (v : G → ℂ) :
    v ∈ Wall.basal (cosetBasis e d) (Prod.snd ⁻¹' I) ↔ ∀ a, cosetSlice e v a ∈ Wall.basal d I := by
  constructor
  · intro hv a
    exact coset_basal_slice e d I v hv a
  · intro h
    exact coset_basal_of_slices e d I v h

end BMSZ.Counting.Hecke
