import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVInvStd
import CombUnipotent.CountingProof.HOneVBarInvStd
import CombUnipotent.CountingProof.HOnePLeft
import CombUnipotent.CountingProof.HOnePBar
import CombUnipotent.CountingProof.HOnePStar

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Commutation of the two involutions passes to left generators. -/
theorem invertIndex_bar_left (i : B) (f : Regular W) (h : invertIndex W (bar cs f) = bar cs (invertIndex W f)) : invertIndex W (bar cs (actLeft cs i f)) = bar cs (invertIndex W (actLeft cs i f)) := by
  rw [← product_simple_left cs i]
  rw [bar_product, invertIndex_product, h, invertIndex_bar_simple cs i]
  rw [invertIndex_product, invertIndex_simple cs i, bar_product]

end BMSZ.Counting.Hecke
