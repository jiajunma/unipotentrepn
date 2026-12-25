import CombUnipotent.CountingProof.Count

/-! # Ordered signatures, repeated bad rows and the two D* orientations -/

namespace BMSZ.Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem example_B :
    count? [2,1,1] .B (3,2) = some 4 ∧ count? [2,1,1] .B (5,0) = some 0 ∧
    count? [2,1,1,1,1] .B (4,3) = some 6 := by decide +kernel

theorem example_CD :
    count? [3,2,2] .C (3,3) = some 2 ∧ count? [3,2,2,1] .D (4,4) = some 4 ∧
    count? [2,1,1] .M (2,2) = some 8 := by
  decide +kernel

theorem example_Cstar :
    count? [3,2,2] .Cstar (4,2) = some 1 ∧ count? [1,1,1] .Cstar (2,0) = some 0 := by
  decide +kernel

theorem example_Dstar :
    count? [3,2,2,1] .Dstar (4,4) .II = some 1 ∧
    count? [2,2] .Dstar (2,2) .II = some 0 ∧ count? [2,2] .Dstar (2,2) .I = some 1 ∧
    count? [] .Dstar (0,0) .II = some 1 := by decide +kernel

theorem invalid :
    count? [2,1] .B (3,1) = none ∧ count? [1,1,2] .B (3,2) = none ∧
    count? [3,2,2] .Cstar (3,3) = none ∧ count? [2,2] .Dstar (3,1) = none ∧
    count? [3,2,2] .C (2,2) = none := by decide +kernel

end BMSZ.Counting
