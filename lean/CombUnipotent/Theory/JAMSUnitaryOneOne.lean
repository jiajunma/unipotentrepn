import CombUnipotent.Theory.JAMSUnitarySingular
import CombUnipotent.Theory.JAMSRealTwo

/-! # All partitions in signature (1,1) and the remaining unitary signatures -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open RankTwo Orbit UnitaryLift

/-- The ordinary and determinant-cover groups in signature (1,1),
with no dimension restriction on the given action. -/
theorem unitary_one_one {cv : Bool} {xs : DualPart} {X : Action (Unitary cv (1, 1))}
    (h : SpecialUnitary cv (1, 1) xs X) : Unitarizable X := by
  rcases le_or_gt 2 xs.length with hl | hl
  · obtain ⟨_, hp, hs⟩ := (Counting.ComplexGroups.valid_A _ _).mp h.1.1
    have hx := partition_of_two xs hs hp hl
    subst xs
    exact unitary_split_singular h
  · exact unitary_single_row h (by omega)

/-- The residual indefinite signatures. Genuine actions need even size. -/
def RemainingUnitaryStatement : Prop :=
  ∀ (cv : Bool) (z : Signs), 0 < z.1 → 0 < z.2 → 3 ≤ z.1 + z.2 →
    (cv = true → (z.1 + z.2) % 2 = 0) → ∀ xs : DualPart, 2 ≤ xs.length →
    ∀ X : Action (Unitary cv z), SpecialUnitary cv z xs X → Unitarizable X

theorem multirow_unitary_iff_remaining :
    MultirowUnitaryStatement ↔ RemainingUnitaryStatement := by
  refine ⟨fun h cv z hp hq _ _ ↦ h cv z hp hq, ?_⟩
  intro h cv z hp hq
  refine all_small_and_remaining (p := fun z ↦ ∀ xs : DualPart, 2 ≤ xs.length →
    ∀ X : Action (Unitary cv z), SpecialUnitary cv z xs X → Unitarizable X)
    (fun _ _ _ hx ↦ unitary_one_one hx) ?_ small_indefinite_signature z hp hq
  intro y hy hy' hn xs hl X hx
  refine h cv y hy hy' hn ?_ xs hl X hx
  rintro rfl
  exact cover_even_or_odd _ (no_odd_genuine hx)

theorem reduced_one_one : Theorem21 ↔
    RemainingLinearStatement ∧ RemainingUnitaryStatement ∧ PositiveRankClassicalStatement := by
  rw [reduced_real_two, multirow_unitary_iff_remaining]

end BMSZ.Theory.Paper.JAMS
