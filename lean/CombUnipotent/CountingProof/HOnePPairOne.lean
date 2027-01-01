import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePPairBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Evaluation at the identity equals the trace. -/
theorem pairing_one (f : Regular W) : pairing W (standard 1) f = trace W f := by
  rw [pairing_standard]
  rfl

end BMSZ.Counting.Hecke
