import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- A full compact letter is an ordered product. -/
theorem ordered_compact (X : ι → HCModule S) (k : S.K.G) :
    jointTuple X (FreeAlgebra.ι ℂ (Sum.inr k)) = orderedTuple X (1, k) := by
  funext i
  change (X i).joint.d (FreeAlgebra.ι ℂ (Sum.inr k)) =
    (X i).M.d 1 * (X i).action k
  rw [(X i).joint_right, map_one, one_mul]

end BMSZ.Counting.Continuation.AV.Packet
