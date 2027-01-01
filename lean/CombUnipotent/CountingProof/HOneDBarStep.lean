import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDBarL
import CombUnipotent.CountingProof.HOneDRInv
import CombUnipotent.CountingProof.HOneDBarI
import CombUnipotent.CountingProof.HOneDLInv

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Extending compatibility to one more simple factor. -/
theorem signed_bar_step [Fintype W] {b : W} (hb : cs.IsLongest b) (i : B) (g : Regular W) (h : ∀ f : Regular W, signedPair cs b (bar cs f) (bar cs g) = LaurentPolynomial.invert (signedPair cs b f g)) (f : Regular W) : signedPair cs b (bar cs f) (bar cs (actLeft cs i g)) = LaurentPolynomial.invert (signedPair cs b f (actLeft cs i g)) := by
  rw [bar_simple_vector cs i g,
    signed_inverse_right cs hb i (bar cs f) (bar cs g),
    ← bar_inverse_vector cs i f,
    h (actLeft cs i f - parameter • f),
    signed_inverse_left cs hb i f g, map_neg, neg_neg]

end BMSZ.Counting.Hecke
