import CombUnipotent.Theory.JAMSDeckDifferential

/-! # The genuine cover in every positive dimension -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Analysis BMSZ.Theory.UnitaryLift
open BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.ScalarCircle
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant
open scoped Matrix.Norms.Operator Real

theorem genuine_any_finite_piece_iff {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hk :
    Killed (linearValues xs) d) :
    FinitePiece d ↔ z.1 + z.2 = 0 := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1.1
  letI : Nontrivial X.V := h.1.2.1.1
  rw [finite_piece_iff hs hp hk]
  constructor
  · intro hl
    by_contra he
    have hm := genuine_multirow h (Nat.pos_of_ne_zero he)
    omega
  · intro he
    rw [genuine_size_zero_parameter h he]
    simp

theorem genuine_infinite {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (hn : 0 < z.1 + z.2) :
    ¬ FiniteDimensional ℂ X.V := by exact multirow_infinite h.1 (genuine_multirow h hn)

theorem genuine_no_piece {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (hn : 0 < z.1 + z.2) {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ]
    Module.End ℂ X.V} (hk : Killed (linearValues xs) d) :
    ¬ FinitePiece d := by
  obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1.1
  letI : Nontrivial X.V := h.1.2.1.1
  intro hf
  have hl := (finite_piece_iff hs hp hk).mp hf
  have hm := genuine_multirow h hn
  omega

theorem genuine_no_special_piece {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (hn : 0 < z.1 + z.2) :
    ¬ SpecialPiece (unitaryMatrix (cv := true) (z := z)) xs X := by
  intro hp
  have hl := special_piece_length hp
  have hm := genuine_multirow h hn
  omega

theorem genuine_parameter_size {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) (hn : 0 < z.1 + z.2) :
    2 ≤ z.1 + z.2 ∧ (z.1 + z.2) % 2 = 0 ∧ 2 ≤ xs.length := by
  have hp : (z.1 + z.2) % 2 ≠ 1 := no_odd_genuine h
  exact ⟨by omega, by omega, genuine_multirow h hn⟩

theorem genuine_single_iff_zero {z : Signs} {xs : DualPart} {X : Action (Unitary true z)} (h :
    SpecialUnitary true z xs X) :
    xs.length ≤ 1 ↔ z.1 + z.2 = 0 := by
  constructor
  · intro hl
    by_contra he
    have hm := genuine_multirow h (Nat.pos_of_ne_zero he)
    omega
  · intro he
    rw [genuine_size_zero_parameter h he]
    simp

theorem genuine_single_row_empty {z : Signs} (hn : 0 < z.1 + z.2) {xs : DualPart} (hl : xs.length ≤
    1) :
    ¬ ∃ X : Action (Unitary true z), SpecialUnitary true z xs X := by
  rintro ⟨X, h⟩
  have hm := genuine_multirow h hn
  omega

end BMSZ.Theory.Paper.JAMS.Family
