import CombUnipotent.Howe.PairedExchange

/-!
# The smooth correspondence from the target alone

A nonzero map for just the target action supplies a simple partner for
the very same oscillator and the original product action.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Contragredient

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X : Action A.G} {Y : Action S.G}

theorem target_of_paired (h : P.howePair.Paired X Y) : P.TargetOccurs Y := by
  obtain ⟨hx,_,hy,_,f,hf,hn⟩ := h
  let b := pairedSlices (P := P) hx hy hf
  obtain ⟨L,w,hw⟩ := paired_nonzero (P := P) hx hy hf hn
  refine ⟨⟨⟨b.B L,b.contB L⟩,?_⟩,w,hw⟩
  intro g v
  have e := b.covB g 1 L v
  rw [map_one] at e
  exact e

variable (c : CasselmanWallach P.target (operators Y))

include c in
theorem target_occurs_iff_paired (sy : Y.Simple) :
    P.TargetOccurs Y ↔ ∃ X : Action A.G, P.howePair.Paired X Y := by
  constructor
  · intro h
    have hc : CasselmanWallach P.reversed.source (operators (conjugateRep c)) := c.conjugate
    obtain ⟨U,hu⟩ := (P.reversed.source_occurs_iff_paired hc (conjugate_simple c sy)).mp
      ((exchange_occurrence (P := P) c).mp h)
    have d : CasselmanWallach P.source (operators U) := hu.2.2.1
    exact ⟨_,restore_paired c d sy hu⟩
  rintro ⟨X,h⟩
  exact target_of_paired h

include c in
theorem target_duality (sy : Y.Simple) (h : P.TargetOccurs Y) :
    ∃ X : Action A.G, P.howePair.Paired X Y ∧ P.howePair.W.AtMostOne (tensor Y X) ∧
      ∀ U : Action A.G, P.howePair.Paired U Y → Isomorphic X U := by
  obtain ⟨X,k⟩ := (P.target_occurs_iff_paired c sy).mp h
  exact ⟨X,k,P.paired_multiplicity k.1 k.2.1 c sy,fun _ ↦ P.paired_source k⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
