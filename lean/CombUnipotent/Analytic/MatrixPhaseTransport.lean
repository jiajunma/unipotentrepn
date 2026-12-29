import CombUnipotent.Analytic.MatrixEigenPhase
import CombUnipotent.Analytic.UnitDifferential
import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.MatrixPrincipalString
import CombUnipotent.Analytic.MatrixDiagonalCriterion

/-! # Transporting a scalar action through an intertwiner -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_phase_similar {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) (A : (ι
    → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (h : ∀ x, Matrix.toLin' Y (A x) = A (Matrix.toLin' X x)) (s : ℂ) :
    Y = Matrix.scalar ι s ↔ X = Matrix.scalar ι s := by
  rw [matrix_phase_scalar_action Y s, matrix_phase_scalar_action X s]
  constructor
  · intro hY x
    apply A.injective
    rw [← h x, hY, map_smul]
  · intro hX y
    obtain ⟨x, rfl⟩ := A.surjective y
    rw [h x, hX, map_smul]

end BMSZ.Counting.Analytic
