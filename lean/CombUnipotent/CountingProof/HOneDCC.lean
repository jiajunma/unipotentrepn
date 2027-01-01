import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDBar
import CombUnipotent.CountingProof.HOneVFixedCol

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Pairing two canonical columns is fixed under inversion. -/
theorem signed_canonical_fixed [Fintype W] {b : W} (hb : cs.IsLongest b) (y t : W) :
    LaurentPolynomial.invert (signedPair cs b (canonical cs y) (canonical cs t)) =
      signedPair cs b (canonical cs y) (canonical cs t) := by
  rw [← signed_bar cs hb, canonical_fixed cs y, canonical_fixed cs t]

end BMSZ.Counting.Hecke
