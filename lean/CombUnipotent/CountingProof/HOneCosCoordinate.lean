import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Coordinates are obtained by expanding a slice. -/
theorem cosetCoordinates_apply [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) (v : G → ℂ) (c : C) (j : H) :
    cosetCoordinates e d v (c,j) = d.repr (cosetSlice e v c) j := by
  change d.equivFun (cosetSlice e v c) j = _
  rw [Basis.equivFun_apply]

end BMSZ.Counting.Hecke
