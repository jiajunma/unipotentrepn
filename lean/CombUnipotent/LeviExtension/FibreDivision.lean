import CombUnipotent.LeviExtension.LineEvaluation
import CombUnipotent.LeviExtension.AxisRetraction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-! # Linear division in the compact module -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module MvPolynomial

/-- Uniqueness of division by the regular scalar forces the quotient to be linear. -/
theorem fibre_division {Y : Type} [AddCommGroup Y] [Module Plane Y]
    (A : End Plane Y) (hi : Function.Injective (fun y : Y ↦ Columns.t • y))
    (u : Y → Y) (h : ∀ y, A y = Columns.t • u y) :
  ∃ d : End Plane Y, ∀ y, d y = u y := by
  refine ⟨{ toFun := u, map_add' := ?_, map_smul' := ?_ }, fun y ↦ rfl⟩
  · intro x y
    apply hi
    change Columns.t • u (x + y) = Columns.t • (u x + u y)
    rw [smul_add, ← h (x + y), ← h x, ← h y, map_add]
  · intro r x
    apply hi
    change Columns.t • u (r • x) = Columns.t • (r • u x)
    rw [← h (r • x), A.map_smul r x, h x]
    exact smul_comm r Columns.t (u x)

end BMSZ.Theory.LeviExtension.CompactLift
