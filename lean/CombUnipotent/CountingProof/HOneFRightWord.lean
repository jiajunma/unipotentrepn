import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFRight

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Transport of right products for every word. -/
theorem transport_rightWord (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (l : List B) (v : Regular W) :
    transport e (OAI.KLInvariance.Hecke.rightWord cs parameter l v) =
      OAI.KLInvariance.Hecke.rightWord cs' parameter (l.map f) (transport e v) := by
  induction l generalizing v with
  | nil =>
      simp [OAI.KLInvariance.Hecke.rightWord_nil]
  | cons i l ih =>
      simp only [List.map_cons, OAI.KLInvariance.Hecke.rightWord_cons,
        Module.End.mul_apply]
      change transport e (actRight cs i
          (OAI.KLInvariance.Hecke.rightWord cs parameter l v)) =
        actRight cs' (f i)
          (OAI.KLInvariance.Hecke.rightWord cs' parameter (l.map f)
            (transport e v))
      rw [transport_right (cs := cs) (cs' := cs') e f hs i, ih v]

end BMSZ.Counting.Hecke
