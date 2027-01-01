import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneFIndex
import CombUnipotent.CountingProof.HOneLCell

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {M : CoxeterMatrix B} {B' : Type u'} {M' : CoxeterMatrix B'}
variable {W W' : Type} [Group W] [Group W']
variable (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
variable {L L' : Type} [Fintype L] [Fintype L']
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Signed transport preserves every resolution multiplicity. -/
theorem signed_label_multiplicity [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o : W) (i : L) : T.mult (rightCell (simpleBasis cs' hb') (e (b * o))) (twistLabel e (lengthCharacter cs) S T i) = S.mult (rightCell (simpleBasis cs hb) o) i := by
  rw [cellMultiplicity_resolution T, cellMultiplicity_resolution S]
  exact signed_label_cellMultiplicity cs cs' e f hs S T hb hb' o i

end BMSZ.Counting.Hecke
