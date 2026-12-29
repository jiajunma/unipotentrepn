import CombUnipotent.Theory.JAMSFinitePiece
import CombUnipotent.Theory.JAMSPacket

/-! # Finite Lie subspaces on a witness of the actual test in (2.2) -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit

variable {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
  {xs : DualPart} {X : Action G}

/-- The finite-dimensional invariant subspace belongs to the same differential
that witnesses the category and annihilator conditions of (2.2). -/
def SpecialPiece (m : G → Mat n) (xs : DualPart) (X : Action G) : Prop :=
  Counting.ComplexGroups.Valid .A n xs ∧ X.Simple ∧
    ∃ d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V, TypeACW m X d ∧
      Differentiates m X d ∧ Family.Killed (linearValues xs) d ∧ FinitePiece d

theorem special_of_piece (h : SpecialPiece m xs X) : SpecialA m xs X := by
  obtain ⟨hv, hs, d, hc, hd, hk, _⟩ := h
  exact ⟨hv, hs, d, hc, hd, hk⟩

theorem piece_of_finite [FiniteDimensional ℂ X.V] (h : SpecialA m xs X) :
    SpecialPiece m xs X := by
  obtain ⟨hv, hs, d, hc, hd, hk⟩ := h
  letI : Nontrivial X.V := hs.1
  exact ⟨hv, hs, d, hc, hd, hk, finite_piece_top d⟩

end BMSZ.Theory.Paper.JAMS
