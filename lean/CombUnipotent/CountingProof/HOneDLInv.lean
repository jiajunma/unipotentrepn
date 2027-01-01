import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDAdj
import CombUnipotent.CountingProof.HOneDLSub
import CombUnipotent.CountingProof.HOneDLSmul

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- An inverse factor in the left slot. -/
theorem signed_inverse_left [Fintype W] {b : W} (hb : cs.IsLongest b) (i : B) (f g : Regular W) :
    signedPair cs b (actLeft cs i f - parameter • f) g =
      -signedPair cs b f (actLeft cs i g) := by
  rw [signedPair_sub_left cs b, signedPair_smul_left cs b,
    ← signed_adjoint cs hb i f g]
  abel

end BMSZ.Counting.Hecke
