import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- Simultaneous evaluation is multiplicative. -/
theorem ordered_mul (X : ι → HCModule S) (a b : S.PairAlgebra) :
    jointTuple X (a * b) = jointTuple X a * jointTuple X b := by
  funext i
  exact map_mul (X i).joint.d a b

end BMSZ.Counting.Continuation.AV.Packet
