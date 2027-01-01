import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLOccurs
import CombUnipotent.CountingProof.HOneLBijective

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

/-- The signed bijection restricts to the entire family of occurring labels. -/
theorem signed_family_equiv [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o : W) : ∃ E : {i : L // S.mult (rightCell (simpleBasis cs hb) o) i ≠ 0} ≃ {j : L' // T.mult (rightCell (simpleBasis cs' hb') (e (b * o))) j ≠ 0}, ∀ i, (E i).val = twistLabel e (lengthCharacter cs) S T i.val := by
  let E : L ≃ L' :=
    Equiv.ofBijective _ (signed_label_bijective cs cs' e f hs S T)
  refine ⟨Equiv.subtypeEquiv E ?_, ?_⟩
  · intro i
    exact signed_label_occurs cs cs' e f hs S T hb hb' o i
  · intro i
    rfl

end BMSZ.Counting.Hecke
