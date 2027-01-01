import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDAdj
import CombUnipotent.CountingProof.HOneDRSub
import CombUnipotent.CountingProof.HOneDRSmul

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- An inverse factor in the right slot. -/
theorem signed_inverse_right [Fintype W] {b : W} (hb : cs.IsLongest b) (i : B) (f g : Regular W) : signedPair cs b f (actLeft cs i g - parameter • g) = -signedPair cs b (actLeft cs i f) g := by
  rw [signedPair_sub_right, signedPair_smul_right, ← signed_adjoint cs hb i f g]
  abel

end BMSZ.Counting.Hecke
