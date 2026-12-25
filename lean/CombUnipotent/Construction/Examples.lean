import CombUnipotent.Construction.Count

/-! # The determinant factor at the boundary of the induction -/

namespace BMSZ.Construction
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem count_examples :
    count? [] .B (0,1) = some 2 ∧ count? [] .D (0,0) = some 1 ∧
    count? [2,2] .D (2,2) = some 2 ∧ count? [2,2] .D (3,1) = some 0 ∧
    count? [2,2] .Dstar (2,2) = some 1 := by decide +kernel

theorem mixed_examples :
    count? [2,1,1] .B (3,2) = some 8 ∧ count? [3,2,2,1] .D (4,4) = some 8 ∧
    count? [3,2,2] .C (3,3) = some 2 ∧ count? [2,1,1] .M (2,2) = some 8 ∧
    count? [3,2,2] .Cstar (4,2) = some 1 ∧ count? [2,2] .Cstar (2,2) = none := by
  decide +kernel

end BMSZ.Construction
