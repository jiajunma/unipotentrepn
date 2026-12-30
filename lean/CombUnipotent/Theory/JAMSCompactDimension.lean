import CombUnipotent.Theory.JAMSCompactOperatorPiece

/-! # Finite dimensionality from the compact operators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Theory.InducedUnitary

theorem finite_of_compact_group {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] (X : Action G) [PolynormableSpace ℂ
    X.V] [FirstCountableTopology X.V] (hs : X.Simple) (hc : @CompleteSpace X.V
    (IsTopologicalAddGroup.rightUniformSpace _)) (ho : ∀ v, Continuous fun g ↦ X.act g v) :
    FiniteDimensional ℂ X.V := by
  obtain ⟨S, hn, hf, hi⟩ :=
    finite_piece_of_compact_operators X (MonoidHom.id G) hs.1 hc ho (fun g ↦ ⟨g, rfl⟩)
  exact finite_of_simple_piece X hs S hn hf hi

theorem finite_of_compact_operators {G K : Type} [Group G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K] (X : Action G)
    (i : K →* G) [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V] (hs : X.Simple) (hc :
    @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _)) (ho : ∀ v, Continuous fun k ↦
    X.act (i k) v) (ha : ∀ g : G, ∃ k : K, X.act g = X.act (i k)) :
    FiniteDimensional ℂ X.V := by
  obtain ⟨S, hn, hf, hi⟩ := finite_piece_of_compact_operators X i hs.1 hc ho ha
  exact finite_of_simple_piece X hs S hn hf hi

end BMSZ.Theory.Paper.JAMS.Family
