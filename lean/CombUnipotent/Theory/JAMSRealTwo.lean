import CombUnipotent.Theory.JAMSRealSingular
import CombUnipotent.Theory.JAMSMultirow

/-! # The full real rank two row of Theorem 2.1 and the remaining ranks -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit UnitaryLift

/-- Both partitions of two on the real general linear group. -/
theorem real_two {xs : DualPart} {X : Action (RealGL 2)}
    (h : SpecialA realMatrix xs X) : Unitarizable X := by
  rcases le_or_gt 2 xs.length with hl | hl
  · obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1
    have hx := RankTwo.partition_of_two xs hs hp hl
    subst xs
    exact real_singular h
  · exact real_single_row h (by omega)

/-- Ranks are over the indicated division ring. The quaternionic range
still starts in rank two and has partitions of twice the rank. -/
def RemainingLinearStatement : Prop :=
  (∀ (n : ℕ), 3 ≤ n → ∀ xs : DualPart, 2 ≤ xs.length → ∀ X : Action (RealGL n),
    SpecialA realMatrix xs X → Unitarizable X) ∧
  (∀ (n : ℕ), 2 ≤ n → ∀ xs : DualPart, 2 ≤ xs.length → ∀ X : Action (QuaternionGL n),
    SpecialA quaternionMatrix xs X → Unitarizable X)

theorem multirow_iff_remaining : MultirowLinearStatement ↔ RemainingLinearStatement := by
  refine ⟨fun h ↦ ⟨fun n hn ↦ h.1 n (by omega), h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
  intro n hn xs hl X hx
  rcases eq_or_lt_of_le hn with rfl | hn'
  · exact real_two hx
  · exact h.1 n hn' xs hl X hx

theorem reduced_real_two : Theorem21 ↔
    RemainingLinearStatement ∧ MultirowUnitaryStatement ∧ PositiveRankClassicalStatement := by
  rw [reduced_multirow, multirow_iff_remaining]

end BMSZ.Theory.Paper.JAMS
