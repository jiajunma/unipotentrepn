import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneWTEntry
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

/-- The two column basis action matrices agree under transport. -/
theorem transport_column_entry [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (p : W × W) (i j : W) : regularEntry (columnBasis cs') (e p.1, e p.2) (e i) (e j) = regularEntry (columnBasis cs) p i j := by
  rw [column_entry cs' hb' (e p.1, e p.2) (e i) (e j),
    column_entry cs hb p i j]
  apply transport_columnDot e
  · intro x
    exact transport_complexDual cs cs' e f hs b j x
  · intro x
    exact transport_regularOperator e p (complexColumn cs i)
      (complexColumn cs' (e i))
      (fun y => transport_complexColumn cs cs' e f hs i y) x

end BMSZ.Counting.Hecke
