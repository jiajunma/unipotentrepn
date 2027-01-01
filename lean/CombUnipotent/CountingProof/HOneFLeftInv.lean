import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFLeft

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The inverse generators are intertwined. -/
theorem transport_leftInv (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (i : B) (v : Regular W) :
    transport e (OAI.KLInvariance.Hecke.leftInv cs parameter i v) =
      OAI.KLInvariance.Hecke.leftInv cs' parameter (f i) (transport e v) := by
  simp only [OAI.KLInvariance.Hecke.leftInv, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]
  exact congrArg (fun w : Regular W' => w - parameter • transport e v)
    (transport_left (cs := cs) (cs' := cs') e f hs i v)

end BMSZ.Counting.Hecke
