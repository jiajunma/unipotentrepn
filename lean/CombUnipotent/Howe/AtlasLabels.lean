import CombUnipotent.Howe.AtlasTransport
import CombUnipotent.Analysis.NativePresentation

/-! # Recognizing arbitrary actions on a smooth atlas -/

namespace BMSZ.Theory.GoodTower.Representatives
open BMSZ BMSZ.Theory BMSZ.Theory.GoodTower BMSZ.Theory.GoodCoinvariant
open BMSZ.Theory.Langlands (pull)
open BMSZ.Theory.GoodTower.Representatives
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.InducedUnitary

/-- A unique admitted label exists precisely for the smooth objects on the given real cover. -/
theorem identify_iff {G α : Type} [Group G] {P : α → Action G} {I : Set α}
    (A : Representatives P I) {S : ClassicalGroup} (d : S.CoverData) (i : S.G ≃* G)
    (hA : ∀ X, X ∈ A.cw ↔ CasselmanWallach d (operators (pull i.toMonoidHom X)))
    (X : Action G) :
  (∃! a, a ∈ I ∧ Nonempty (Action.Match X (P a))) ↔
        CasselmanWallach d (operators (pull i.toMonoidHom X)) := by
  constructor
  · rintro ⟨a, ⟨ha, h⟩, _⟩
    have hp := (hA (P a)).mp (A.member a ha)
    obtain ⟨m⟩ := (match_chart i X (P a)).mpr h
    exact hp.transport (equivalence (TypeAPacket.inverse m))
      (intertwines (TypeAPacket.inverse m))
  · intro h
    have hx := (hA X).mpr h
    refine ⟨A.label hx, ⟨A.valid hx, ⟨A.comparison hx⟩⟩, ?_⟩
    rintro a ⟨ha, ⟨m⟩⟩
    exact (A.unique hx a ha m).symm

end BMSZ.Theory.GoodTower.Representatives
