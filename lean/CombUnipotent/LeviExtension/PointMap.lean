import CombUnipotent.LeviExtension.SymbolPoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # The relations under a plane map -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns MvPolynomial

/-- Scalar linearity carries both relations into the destination. -/
theorem point_map {Y : Type} [AddCommGroup Y] [Module Plane Y]
    {W : Type} [AddCommGroup W] [Module Plane W] (f : Y →ₗ[Plane] W)
    {y : Y} (hy : y ∈ pointRelations Y) :
  f y ∈ pointRelations W := by
  obtain ⟨u, v, rfl⟩ := mem_point.mp hy
  exact mem_point.mpr ⟨f u, f v, by rw [map_add, map_smul, map_smul]⟩

end BMSZ.Theory.LeviExtension.CompactLift
