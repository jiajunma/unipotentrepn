import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePPairTrace
import CombUnipotent.CountingProof.HOnePPairInv
import CombUnipotent.CountingProof.HOnePSymmetric
import CombUnipotent.CountingProof.HOnePInverseTwice

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The identity coefficient is a trace on the regular algebra. -/
theorem trace_product (f g : Regular W) :
    trace W (product cs f g) = trace W (product cs g f) := by
  have h1 := pairing_trace cs (invertIndex W f) g
  rw [invertIndex_square] at h1
  have h2 := pairing_trace cs (invertIndex W g) f
  rw [invertIndex_square] at h2
  calc
    trace W (product cs f g) = pairing W (invertIndex W f) g := h1
    _ = pairing W f (invertIndex W g) := pairing_invertIndex f g
    _ = pairing W (invertIndex W g) f := pairing_comm f (invertIndex W g)
    _ = trace W (product cs g f) := h2.symm

end BMSZ.Counting.Hecke
