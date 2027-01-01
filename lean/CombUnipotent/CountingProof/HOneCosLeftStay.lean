import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- There is a left edge at every integral index. -/
theorem integral_left_identity [Fintype H] (d : Basis H ℂ (H → ℂ)) (i : H) :
    Wall.edge (Wall.lhs (doubleAction H)) d i i := by
  refine ⟨1, ?_⟩
  change d.repr ((doubleAction H) (1, 1) (d i)) i ≠ 0
  rw [show ((1 : H), (1 : H)) = (1 : H × H) by rfl, map_one]
  simp

end BMSZ.Counting.Hecke
