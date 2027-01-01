import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneFMult
import CombUnipotent.CountingProof.HOneLPull
import CombUnipotent.CountingProof.HOneLCongr
import CombUnipotent.CountingProof.HOneTMult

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

/-- The signed label has exactly the source multiplicity in the paired component. -/
theorem signed_label_cellMultiplicity [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o : W) (i : L) : cellMultiplicity (simpleBasis cs' hb') (e (b * o)) (T.action (twistLabel e (lengthCharacter cs) S T i)) = cellMultiplicity (simpleBasis cs hb) o (S.action i) := by
  rw [transport_cellMultiplicity cs cs' e f hs hb hb' (b * o)
    (T.action (twistLabel e (lengthCharacter cs) S T i))]
  rw [cellMultiplicity_of_character (simpleBasis cs hb) (b * o)
    ((T.action (twistLabel e (lengthCharacter cs) S T i)).comp e.toMonoidHom)
    (twist (lengthCharacter cs) (S.action i))
    (signed_label_pull_character cs e S T i)]
  exact longest_cell_multiplicity cs hb o (S.action i)

end BMSZ.Counting.Hecke
