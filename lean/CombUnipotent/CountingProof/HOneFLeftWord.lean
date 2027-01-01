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

/-- Transport of left products for every word. -/
theorem transport_leftWord (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (l : List B) (v : Regular W) :
    transport e (OAI.KLInvariance.Hecke.leftWord cs parameter l v) =
      OAI.KLInvariance.Hecke.leftWord cs' parameter (l.map f) (transport e v) := by
  induction l generalizing v with
  | nil =>
      simp [OAI.KLInvariance.Hecke.leftWord_nil]
  | cons i l ih =>
      simp only [List.map_cons, OAI.KLInvariance.Hecke.leftWord_cons,
        mul_apply_eq_comp]
      change transport e (actLeft cs i (OAI.KLInvariance.Hecke.leftWord cs parameter l v)) =
        actLeft cs' (f i) (OAI.KLInvariance.Hecke.leftWord cs' parameter (l.map f) (transport e v))
      rw [transport_left (cs := cs) (cs' := cs') e f hs i, ih v]

end BMSZ.Counting.Hecke
