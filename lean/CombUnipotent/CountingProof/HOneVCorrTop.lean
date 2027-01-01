import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVCorrSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Corrections leave the raised diagonal alone. -/
theorem correction_diagonal (i : B) (x : W) (f : Regular W) (F : W → Regular W)
    (hF : ∀ z ∈ descentSet cs i x, IsColumn cs z (F z))
    (hx : cs.length x < cs.length (cs.simple i * x)) :
    correction cs i x f F (cs.simple i * x) = 0 := by
  apply correction_support cs i x f F hF
  intro h
  exact (not_le_of_gt hx) (length_le_of_bruhat cs h)

end BMSZ.Counting.Hecke
