import CombUnipotent.Theory.JAMSWeightSubspace
import CombUnipotent.Theory.JAMSSpecialPiece
import CombUnipotent.Theory.JAMSMultirow

/-! # The finite-dimensional case of the four type A assertions in Theorem 2.1 -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit UnitaryLift UniversalEnvelopingAlgebra

variable {n : ℕ} {xs : DualPart}

/-- A multirow parameter excludes every nonzero finite-dimensional Lie subspace,
even when the ambient module is infinite-dimensional. -/
theorem finite_piece_iff (hs : xs.sum = n) (hp : ∀ i ∈ xs, 0 < i)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (hd : Family.Killed (linearValues xs) d) :
    FinitePiece d ↔ xs.length ≤ 1 := by
  refine ⟨Highest.finite_piece_length hs hp hd, ?_⟩
  intro hl
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact Highest.stable_line (fun x : Family.linear.Lie n ↦ d (ι ℂ x))
    ((single_row_killed_iff hs hl d).mp hd) v hv

variable {G : Type} [Group G] [TopologicalSpace G] {m : G → Mat n} {X : Action G}

theorem special_piece_length (h : SpecialPiece m xs X) : xs.length ≤ 1 := by
  obtain ⟨hv, hs, d, _, _, hk, hf⟩ := h
  obtain ⟨_, hpos, hsum⟩ := (Counting.ComplexGroups.valid_A _ _).mp hv
  exact Highest.finite_piece_length hsum hpos hk hf

theorem special_piece_iff (h : SpecialA m xs X) :
    SpecialPiece m xs X ↔ xs.length ≤ 1 := by
  refine ⟨special_piece_length, ?_⟩
  intro hl
  obtain ⟨hv, hs, d, hc, hd, hk⟩ := h
  letI : Nontrivial X.V := hs.1
  obtain ⟨_, hpos, hsum⟩ := (Counting.ComplexGroups.valid_A _ _).mp hv
  exact ⟨hv, hs, d, hc, hd, hk, (finite_piece_iff hsum hpos hk).mpr hl⟩

theorem multirow_infinite (h : SpecialA m xs X) (hl : 2 ≤ xs.length) :
    ¬ FiniteDimensional ℂ X.V := by
  intro hfin
  exact (Nat.not_succ_le_self 1) (hl.trans (special_piece_length (piece_of_finite h)))

theorem real_finite_piece {Y : Action (RealGL n)} (h : SpecialPiece realMatrix xs Y) :
    Unitarizable Y :=
  real_single_row (special_of_piece h) (special_piece_length h)

theorem quaternion_finite_piece {Y : Action (QuaternionGL n)}
    (h : SpecialPiece quaternionMatrix xs Y) : Unitarizable Y :=
  quaternion_single_row (special_of_piece h) (special_piece_length h)

theorem unitary_finite_piece {cv : Bool} {z : Signs} {Y : Action (Unitary cv z)}
    (h : SpecialPiece (unitaryMatrix (cv := cv) (z := z)) xs Y)
    (hg : (TypeAPacket.unitary (MulEquiv.refl (Unitary cv z))).Genuine Y) :
    Unitarizable Y :=
  unitary_single_row ⟨special_of_piece h, hg⟩ (special_piece_length h)

theorem real_finite {Y : Action (RealGL n)} [FiniteDimensional ℂ Y.V]
    (h : SpecialA realMatrix xs Y) : Unitarizable Y :=
  real_finite_piece (piece_of_finite h)

theorem quaternion_finite {Y : Action (QuaternionGL n)} [FiniteDimensional ℂ Y.V]
    (h : SpecialA quaternionMatrix xs Y) : Unitarizable Y :=
  quaternion_finite_piece (piece_of_finite h)

theorem unitary_finite {cv : Bool} {z : Signs} {Y : Action (Unitary cv z)}
    [FiniteDimensional ℂ Y.V] (h : SpecialUnitary cv z xs Y) : Unitarizable Y :=
  unitary_finite_piece (piece_of_finite h.1) h.2

end BMSZ.Theory.Paper.JAMS
