import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFSignOrder
import CombUnipotent.CountingProof.HOneTOrder

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Sign twist across the identification reverses the constituent order in both directions. -/
theorem transport_sign_order [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] (X : Representation ℂ W' V) (Y : Representation ℂ W' U) : ConstituentOrder (simpleBasis cs hb) (X.comp e.toMonoidHom) (Y.comp e.toMonoidHom) ↔ ConstituentOrder (simpleBasis cs' hb') (twist (lengthCharacter cs') Y) (twist (lengthCharacter cs') X) := by
  exact (transport_constituent_order cs cs' e f hs hb hb' X Y).trans
    (sign_constituent_order cs' hb' X Y)

end BMSZ.Counting.Hecke
