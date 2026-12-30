import CombUnipotent.Theory.JAMSFiniteCompactPiece

/-! # Finite subspaces on a simple action with compact operator image -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Theory.InducedUnitary

theorem finite_of_simple_piece {G : Type} [Group G] (X : Action G) (hs : X.Simple) (S : Submodule ℂ
    X.V) (hn : Nontrivial S) (hf : FiniteDimensional ℂ S) (hi : ∀ g v, v ∈ S → X.act g v ∈ S) :
    FiniteDimensional ℂ X.V := by
  letI : FiniteDimensional ℂ S := hf
  have ht : S = ⊤ :=
    (hs.2 S S.closed_of_finiteDimensional hi).resolve_left
      (Submodule.nontrivial_iff_ne_bot.mp hn)
  apply FiniteDimensional.of_surjective S.subtype
  intro x
  exact ⟨⟨x, by rw [ht]; simp⟩, rfl⟩

theorem finite_piece_of_compact_operators {G K : Type} [Group G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K] (X : Action G)
    (i : K →* G) [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V] (hn : Nontrivial X.V) (hc :
    @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _)) (ho : ∀ v, Continuous fun k ↦
    X.act (i k) v) (ha : ∀ g : G, ∃ k : K, X.act g = X.act (i k)) :
    ∃ S : Submodule ℂ X.V, Nontrivial S ∧ FiniteDimensional ℂ S ∧ ∀ g v, v ∈ S → X.act g v ∈ S
      := by
  obtain ⟨S, hs, hf, hk, _⟩ := finite_compact_piece X i hn hc ho
  refine ⟨S, hs, hf, ?_⟩
  intro g v hv
  obtain ⟨k, he⟩ := ha g
  rw [he]
  exact hk k v hv

end BMSZ.Theory.Paper.JAMS.Family
