import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- A single enveloping letter is an ordered product. -/
theorem ordered_lie (X : ι → HCModule S) (a : D.U) :
    jointTuple X (FreeAlgebra.ι ℂ (Sum.inl a)) = orderedTuple X (a, 1) := by
  funext i
  change (X i).joint.d (FreeAlgebra.ι ℂ (Sum.inl a)) = (X i).M.d a * (X i).action 1
  rw [(X i).joint_left, map_one, mul_one]

end BMSZ.Counting.Continuation.AV.Packet
