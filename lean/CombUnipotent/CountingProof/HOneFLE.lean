import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFWords

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- A transported reduced expression bounds the new length. -/
theorem transport_length_le (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (w : W) :
    cs'.length (e w) ≤ cs.length w := by
  obtain ⟨l, hl, hw⟩ := cs.exists_isReduced w
  calc
    cs'.length (e w) = cs'.length (cs'.wordProd (l.map f)) := by
      rw [hw, transport_word cs cs' e f hs l]
    _ ≤ (l.map f).length := cs'.length_wordProd_le _
    _ = l.length := by simp
    _ = cs.length w := by
      rw [hw]
      exact hl.eq.symm

end BMSZ.Counting.Hecke
