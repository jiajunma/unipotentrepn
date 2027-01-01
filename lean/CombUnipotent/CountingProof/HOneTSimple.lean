import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneWCEntry
import CombUnipotent.CountingProof.HOneTColumn
import CombUnipotent.CountingProof.HOneTDual
import CombUnipotent.CountingProof.HOneTOperator
import CombUnipotent.CountingProof.HOneTDot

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

/-- The two simple basis action matrices agree under transport. -/
theorem transport_simple_entry [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (p : W × W) (i j : W) : regularEntry (simpleBasis cs' hb') (e p.1, e p.2) (e i) (e j) = regularEntry (simpleBasis cs hb) p i j := by
  rw [simple_entry cs' hb' (e p.1, e p.2) (e i) (e j), simple_entry cs hb p i j]
  apply transport_columnDot e
  · intro x
    exact transport_complexColumn cs cs' e f hs j x
  · intro x
    exact transport_regularOperator e p (complexDual cs b i)
      (complexDual cs' (e b) (e i)) (fun y => transport_complexDual cs cs' e f hs b i y) x

end BMSZ.Counting.Hecke
