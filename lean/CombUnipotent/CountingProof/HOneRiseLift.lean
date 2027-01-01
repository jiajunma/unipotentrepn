import CombUnipotent.CountingProof.HOneTImage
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

/-- Every vertex of the transported double cell has a preimage in the original cell. -/
theorem dual_cell_preimage [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o : W) (y : W') (hy : y ∈ regularCell (simpleBasis cs' hb') (e (b * o))) : ∃ x ∈ regularCell (simpleBasis cs hb) o, e (b * x) = y := by
  have h := transport_double_image cs cs' e f hs hb hb' o
  unfold regularCell at hy ⊢
  rw [← h] at hy
  exact hy

end BMSZ.Counting.Hecke
