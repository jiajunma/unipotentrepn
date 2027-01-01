import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFMult
import CombUnipotent.CountingProof.HOneTMult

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

/-- Multiplicity is preserved by transport followed by sign on the target. -/
theorem transport_longest_multiplicity [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) [FiniteDimensional ℂ V] (o : W) (X : Representation ℂ W' V) : cellMultiplicity (simpleBasis cs' hb') (e (b * o)) (twist (lengthCharacter cs') X) = cellMultiplicity (simpleBasis cs hb) o (X.comp e.toMonoidHom) := by
  rw [map_mul]
  exact (longest_cell_multiplicity cs' hb' (e o) X).trans
    (transport_cellMultiplicity cs cs' e f hs hb hb' o X)

end BMSZ.Counting.Hecke
