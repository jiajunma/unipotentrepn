import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFMean
import CombUnipotent.CountingProof.HOneTCharacter
import CombUnipotent.CountingProof.HOneTTrace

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

/-- Reindexing preserves the actual multiplicities on right components. -/
theorem transport_cellMultiplicity [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) [FiniteDimensional ℂ V] (o : W) (X : Representation ℂ W' V) : cellMultiplicity (simpleBasis cs' hb') (e o) X = cellMultiplicity (simpleBasis cs hb) o (X.comp e.toMonoidHom) := by
  apply Nat.cast_injective (R := ℂ)
  rw [cellMultiplicity_mean (simpleBasis cs' hb') (e o) X,
    cellMultiplicity_mean (simpleBasis cs hb) o (X.comp e.toMonoidHom)]
  symm
  apply mean_equiv e.toEquiv
  intro g
  have h₁ := transport_rightCell_character cs cs' e f hs hb hb' o g
  have h₂ := transport_pull_character e X g
  change
    Representation.character (rightCell (simpleBasis cs hb) o) g *
        Representation.character (X.comp e.toMonoidHom) g⁻¹ =
      Representation.character (rightCell (simpleBasis cs' hb') (e o)) (e g) *
        Representation.character X ((e g)⁻¹)
  exact congrArg₂ (fun a b : ℂ => a * b) h₁.symm h₂

end BMSZ.Counting.Hecke
