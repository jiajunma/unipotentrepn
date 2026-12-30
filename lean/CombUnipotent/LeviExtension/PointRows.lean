import CombUnipotent.LeviExtension.SymbolPoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Membership in the relations on free rows -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns MvPolynomial

/-- Choose the two quotients together in all coordinates. -/
theorem point_rows {ι : Type} (x : ι → Plane)
    (h : ∀ i, ∃ a b : Plane, x i = Columns.t * a + (Columns.s - 1) * b) :
  x ∈ pointRelations (ι → Plane) := by
  choose a b hab using h
  apply CompactLift.mem_point.mpr
  refine ⟨a, b, ?_⟩
  funext i
  exact (hab i).symm

end BMSZ.Theory.LeviExtension.CompactLift
