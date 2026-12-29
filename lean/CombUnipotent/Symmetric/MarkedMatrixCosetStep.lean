import CombUnipotent.Symmetric.MarkedClassFamilies
import CombUnipotent.Symmetric.MarkedIndexFamily
import CombUnipotent.Symmetric.MarkedMonomialLie
import CombUnipotent.Symmetric.MarkedShiftDefinition

/-! # Evaluating a translate and its integral differential -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.Frame
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_shift_rebase {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : Basis (Fin n) ℂ V) (a : S n) {G : Type} [Group G]
    (ρ : G →* V ≃ₗ[ℂ] V) [TopologicalSpace G] (φ : G →* ℂ) (K : Subgroup G) (w b ν : Fin n → ℤ) :
    matrixShift ρ φ K B a (translateWeight w b) ν = matrixShift ρ φ K B a w (b + ν) := by
  have h := cosetChart_origin B a w b ν
  rw [cosetChart_functional, cosetChart_functional] at h
  unfold matrixShift
  exact congrArg (fun t : Dual ℂ (diagonalLie B) ↦ t + matrixDelta ρ φ K B a) h

end BMSZ.Counting.Symmetric.Marked.Cartan
