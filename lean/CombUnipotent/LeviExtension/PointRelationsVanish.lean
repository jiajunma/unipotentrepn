import CombUnipotent.LeviExtension.SymbolPoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # The unit symbol relations on a map -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns MvPolynomial

/-- If the parameters act by zero and one, the map kills both relations. -/
theorem point_relations_vanish {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    {W : Type} [AddCommGroup W] [Module ℂ W] (σ : Y →ₗ[ℂ] W)
    (ht : ∀ y, σ (Columns.t • y) = 0) (hs : ∀ y, σ (Columns.s • y) = σ y)
    {y : Y} (h : y ∈ pointRelations Y) :
  σ y = 0 := by
  obtain ⟨u, v, huv⟩ := CompactLift.mem_point.mp h
  rw [← huv, map_add, ht, sub_smul, one_smul, map_sub, hs, sub_self, zero_add]

end BMSZ.Theory.LeviExtension.CompactLift
