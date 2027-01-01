import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVInvLE

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The strong order is reflected by inversion. -/
theorem bruhat_inverse_iff (cs : CoxeterSystem M W) (x y : W) : BruhatLE cs x⁻¹ y⁻¹ ↔ BruhatLE cs x y := by
  constructor
  · intro h
    simpa using bruhat_inverse cs h
  · intro h
    exact bruhat_inverse cs h

end BMSZ.Counting.Hecke
