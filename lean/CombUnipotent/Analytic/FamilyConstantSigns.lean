import CombUnipotent.Analytic.FamilySignLaws
import CombUnipotent.Analytic.FamilyStandard
import CombUnipotent.Analytic.FamilyCoordinates
import CombUnipotent.Analytic.StandardDiagonalPeriods

/-! # Order of a sign tuple and the simultaneous negative -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_signs_square {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (k : ι → ℕ) :
    familySigns n k ^ 2 = 1 := by
  rw [pow_two]
  simpa only [family_signs_inverse (n := n) k] using inv_mul_cancel (familySigns n k)

theorem family_signs_constant {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (j : ℕ) :
    familySigns n (fun _ => j) = (-1 : (FamilyAlgebra n)ˣ) ^ j := by
  apply (family_unit_coordinates (n := n)).injective
  funext i
  change familyUnitAt n i (familySigns n (fun _ => j)) =
    familyUnitAt n i ((-1 : (FamilyAlgebra n)ˣ) ^ j)
  have h (k : ι → ℕ) : familyUnitAt n i (familySigns n k) =
      (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ k i :=
    Units.ext rfl
  have hneg : familyUnitAt n i (-1) = -1 := Units.ext rfl
  rw [h, map_pow, hneg]

end BMSZ.Counting.Analytic
