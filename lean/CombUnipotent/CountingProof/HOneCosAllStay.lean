import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- There is a product edge at every integral index. -/
theorem integral_product_identity [Fintype H] (d : Basis H ℂ (H → ℂ)) (i : H) :
    Wall.edge (doubleAction H) d i i := by
  refine ⟨1, ?_⟩
  rw [map_one]
  simp

end BMSZ.Counting.Hecke
