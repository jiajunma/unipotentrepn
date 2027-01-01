import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFWords
import CombUnipotent.CountingProof.HOneFLength

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The comparison preserves reduced words in both directions. -/
theorem transport_reduced (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (l : List B) :
    cs'.IsReduced (l.map f) ↔ cs.IsReduced l := by
  change cs'.length (cs'.wordProd (l.map f)) = (l.map f).length ↔
    cs.length (cs.wordProd l) = l.length
  rw [← transport_word (cs := cs) (cs' := cs') e f hs l,
    transport_length (cs := cs) (cs' := cs') e f hs, List.length_map]

end BMSZ.Counting.Hecke
