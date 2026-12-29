import CombUnipotent.Symmetric.MarkedRootAction
import CombUnipotent.Symmetric.MarkedSheetHomeo
import CombUnipotent.Symmetric.MarkedCircleSpan
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Projected tangent vectors of a matrix subgroup at the identity -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
  (ρ : G →* V ≃ₗ[ℂ] V) (φ : G →* ℂ) (K : Subgroup G)

/-- Differentiation of the linear action, expressed without a choice of norm or basis. -/
def MatrixDerivative (c : ℝ → G) (X : End ℂ V) : Prop :=
  ∀ (v : V) (ℓ : Dual ℂ V), HasDerivAt (fun t ↦ ℓ (ρ (c t) v)) (ℓ (X v)) 0

/-- The scalar coordinate is the phase on the determinant sheet and one for the
ordinary linear groups. We retain the projection of the velocity to endomorphisms. -/
def Velocity (X : End ℂ V) : Prop :=
  ∃ c : ℝ → G, Continuous c ∧ c 0 = 1 ∧ (∀ t, c t ∈ K) ∧
    DifferentiableAt ℝ (fun t ↦ φ (c t)) 0 ∧ MatrixDerivative ρ c X

def complexTangent : Submodule ℂ (End ℂ V) := Submodule.span ℂ {X | Velocity ρ φ K X}

variable {ρ φ K} {n : ℕ} (B : Basis (Fin n) ℂ V)

omit [TopologicalSpace G] in
theorem derivative_basis {c : ℝ → G} {X : End ℂ V}
    (h : ∀ (i : Fin n) (ℓ : Dual ℂ V), HasDerivAt (fun t ↦ ℓ (ρ (c t) (B i))) (ℓ (X (B i))) 0) :
    MatrixDerivative ρ c X := by
  intro v ℓ
  rw [← B.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ ↦ (h i ℓ).const_mul _

def diagonalMap : (Fin n → ℂ) →ₗ[ℂ] End ℂ V :=
  (diagonalLie B).incl.toLinearMap.comp (diagonalEquiv B).symm.toLinearMap

theorem diagonalMap_apply (z : Fin n → ℂ) (i : Fin n) :
    diagonalMap B z (B i) = z i • B i := diagonalEquiv_symm_apply B z i

theorem diagonalMap_injective : Function.Injective (diagonalMap B) :=
  fun _ _ h ↦ (diagonalEquiv B).symm.injective (Subtype.ext h)

theorem diagonalMap_coroot (i j : Fin n) :
    diagonalMap B (coroot i j) = (dualRoot B i j).val := by
  change ((diagonalEquiv B).symm _).val = _
  apply congrArg Subtype.val
  apply (diagonalEquiv B).injective
  rw [LinearEquiv.apply_symm_apply]
  funext k
  change axis i k - axis j k = coordinate B k (basisAxis B i - basisAxis B j)
  simp [axis, coordinate_axis, eq_comm]

end BMSZ.Counting.Symmetric.Marked.Cartan
