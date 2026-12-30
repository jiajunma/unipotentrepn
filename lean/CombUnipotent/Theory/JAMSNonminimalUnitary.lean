import CombUnipotent.Theory.JAMSOrdinaryMinimal

/-! # The remaining unitary parameters after the minimal orbit -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Orbit UnitaryLift

/-- The residual assertion of the two unitary rows, retaining the restrictions
of the rank two reduction and excluding the minimal dual partition. -/
def NonminimalUnitaryStatement : Prop :=
  ∀ (cv : Bool) (z : Signs), 0 < z.1 → 0 < z.2 → 3 ≤ z.1 + z.2 →
    (cv = true → (z.1 + z.2) % 2 = 0) → ∀ xs : DualPart, 2 ≤ xs.length →
    xs ≠ [z.1 + z.2 - 1, 1] →
    ∀ X : Action (Unitary cv z), SpecialUnitary cv z xs X → Unitarizable X

end BMSZ.Theory.Paper.JAMS
