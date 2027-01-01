import CombUnipotent.CountingProof.HOneTLongestCell
import CombUnipotent.CountingProof.HeckeDescents

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {L L' : Type}

/-- Transported vertices lie on the corresponding double cell. -/
theorem dual_indices_cell [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o x : W) : x ∈ regularCell (simpleBasis cs hb) o ↔ e (b * x) ∈ regularCell (simpleBasis cs' hb') (e (b * o)) := by
  unfold regularCell
  exact transport_longest_double cs cs' e f hs hb hb' o x

end BMSZ.Counting.Hecke
