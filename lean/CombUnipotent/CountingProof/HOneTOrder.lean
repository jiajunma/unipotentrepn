import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneTMult
import CombUnipotent.CountingProof.HOneTBoth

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

/-- The order witnessed by the two right constituents is preserved. -/
theorem transport_constituent_order [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] (X : Representation ℂ W' V) (Y : Representation ℂ W' U) : ConstituentOrder (simpleBasis cs hb) (X.comp e.toMonoidHom) (Y.comp e.toMonoidHom) ↔ ConstituentOrder (simpleBasis cs' hb') X Y := by
  unfold ConstituentOrder
  constructor
  · rintro ⟨i, j, hi, hj, hij⟩
    refine ⟨e i, e j, ?_, ?_, ?_⟩
    · rw [transport_cellMultiplicity cs cs' e f hs hb hb' i X]
      exact hi
    · rw [transport_cellMultiplicity cs cs' e f hs hb hb' j Y]
      exact hj
    · exact (transport_both_iff cs cs' e f hs hb hb' i j).mp hij
  · rintro ⟨i', j', hi', hj', hij'⟩
    obtain ⟨i, hi⟩ := e.surjective i'
    obtain ⟨j, hj⟩ := e.surjective j'
    subst i'
    subst j'
    refine ⟨i, j, ?_, ?_, ?_⟩
    · rw [← transport_cellMultiplicity cs cs' e f hs hb hb' i X]
      exact hi'
    · rw [← transport_cellMultiplicity cs cs' e f hs hb hb' j Y]
      exact hj'
    · exact (transport_both_iff cs cs' e f hs hb hb' i j).mpr hij'

end BMSZ.Counting.Hecke
