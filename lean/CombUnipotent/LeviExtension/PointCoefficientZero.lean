import CombUnipotent.LeviExtension.SymbolPoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Vanishing of all row evaluations -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns MvPolynomial

/-- At the symbol point both generators vanish in each projected row. -/
theorem point_coefficient_zero {Y : Type} [AddCommGroup Y] [Module Plane Y]
    {ι : Type} (π : Y →ₗ[Plane] (ι → Plane))
    {y : Y} (hy : y ∈ pointRelations Y) (i : ι) :
  eval ![0,1] (π y i) = 0 := by
  obtain ⟨u, v, rfl⟩ := mem_point.mp hy
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp [map_add, map_mul, map_sub, map_one, Columns.t, Columns.s, MvPolynomial.eval_X]

end BMSZ.Theory.LeviExtension.CompactLift
