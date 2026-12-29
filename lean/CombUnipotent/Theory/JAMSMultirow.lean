import CombUnipotent.Theory.JAMSSingleRow
import CombUnipotent.Theory.JAMSZeroLinear
import CombUnipotent.Theory.JAMSZeroUnitary
import CombUnipotent.Theory.JAMSLinear

/-! # The single-row case of Theorem 2.1 on the four type A groups -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit UnitaryLift

theorem real_single_row {n : ℕ} {xs : DualPart} {X : Action (RealGL n)}
    (h : SpecialA realMatrix xs X) (hl : xs.length ≤ 1) : Unitarizable X := by
  obtain ⟨_, hd, hz⟩ := single_row_differential h hl
  exact real_zero_lie h hd hz

theorem quaternion_single_row {n : ℕ} {xs : DualPart} {X : Action (QuaternionGL n)}
    (h : SpecialA quaternionMatrix xs X) (hl : xs.length ≤ 1) : Unitarizable X := by
  obtain ⟨_, hd, hz⟩ := single_row_differential h hl
  exact quaternion_zero_lie h hd hz

theorem unitary_single_row {cv : Bool} {z : Signs} {xs : DualPart}
    {X : Action (Unitary cv z)} (h : SpecialUnitary cv z xs X) (hl : xs.length ≤ 1) :
    Unitarizable X := by
  obtain ⟨_, hd, hz⟩ := single_row_differential h.1 hl
  exact unitary_zero_lie h hd hz

/-- The two higher linear ranks with at least two rows in the dual orbit. -/
def MultirowLinearStatement : Prop :=
  (∀ (n : ℕ), 2 ≤ n → ∀ xs : DualPart, 2 ≤ xs.length → ∀ X : Action (RealGL n),
    SpecialA realMatrix xs X → Unitarizable X) ∧
  (∀ (n : ℕ), 2 ≤ n → ∀ xs : DualPart, 2 ≤ xs.length → ∀ X : Action (QuaternionGL n),
    SpecialA quaternionMatrix xs X → Unitarizable X)

/-- The indefinite groups retain both phases and the original genuineness test. -/
def MultirowUnitaryStatement : Prop :=
  ∀ (cv : Bool) (z : Signs), 0 < z.1 → 0 < z.2 → ∀ xs : DualPart, 2 ≤ xs.length →
    ∀ X : Action (Unitary cv z), SpecialUnitary cv z xs X → Unitarizable X

theorem higher_iff_multirow : HigherLinearStatement ↔ MultirowLinearStatement := by
  refine ⟨fun h ↦ ⟨fun n hn xs _ ↦ h.1 n hn xs, fun n hn xs _ ↦ h.2 n hn xs⟩,
    fun h ↦ ⟨?_, ?_⟩⟩
  · intro n hn xs X hx
    rcases le_or_gt 2 xs.length with hl | hl
    · exact h.1 n hn xs hl X hx
    · exact real_single_row hx (by omega)
  · intro n hn xs X hx
    rcases le_or_gt 2 xs.length with hl | hl
    · exact h.2 n hn xs hl X hx
    · exact quaternion_single_row hx (by omega)

theorem indefinite_iff_multirow : IndefiniteUnitaryStatement ↔ MultirowUnitaryStatement := by
  refine ⟨fun h cv z hp hq xs _ ↦ h cv z hp hq xs, ?_⟩
  intro h cv z hp hq xs X hx
  rcases le_or_gt 2 xs.length with hl | hl
  · exact h cv z hp hq xs hl X hx
  · exact unitary_single_row hx (by omega)

/-- The exact remaining range after compact, low-rank and single-row cases. -/
theorem reduced_multirow : Theorem21 ↔
    MultirowLinearStatement ∧ MultirowUnitaryStatement ∧ PositiveRankClassicalStatement := by
  rw [reduced, higher_iff_multirow, indefinite_iff_multirow]

end BMSZ.Theory.Paper.JAMS
