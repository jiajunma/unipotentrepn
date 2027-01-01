import CombUnipotent.Annihilator.SeriesOrderedTests

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- Covariance puts a product of two ordered words in order. -/
theorem ordered_product (X : ι → HCModule S)
    (a b : D.U) (k l : S.K.G) :
    orderedTuple X (a, k) * orderedTuple X (b, l) = orderedTuple X (a * F.twist (S.includeK.hom k) b, k * l) := by
  funext i
  apply LinearMap.ext
  intro v
  simp only [orderedTuple, Pi.mul_apply, Module.End.mul_apply, map_mul]
  rw [(X i).compatible k b ((X i).action l v)]

end BMSZ.Counting.Continuation.AV.Packet
