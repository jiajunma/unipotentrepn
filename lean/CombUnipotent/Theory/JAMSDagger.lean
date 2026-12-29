import CombUnipotent.Theory.JAMSStarForm
import CombUnipotent.Theory.JAMSStarFormProofs
import CombUnipotent.Theory.JAMSAdjointModel
import Mathlib.Analysis.Matrix.Order

/-! # The adjoint representation on the defining Lie algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.AdjointSpace

open Matrix UniversalEnvelopingAlgebra
open scoped ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

variable {f : Family} {n : ℕ}

theorem skew_star (f : Family) (A : Mat n)
    (ha : Aᵀ * f.gram n = f.gram n * (-A)) :
    (Aᴴ)ᵀ * f.gram n = f.gram n * (-Aᴴ) := by
  by_cases h : f = .linear
  · rw [h, linear_gram, mul_zero, zero_mul]
  · exact conjTranspose_skew _ _ (gram_unit f h n) ha

/-- Conjugate transpose preserves each of the three Lie algebras. -/
def dagger (x : f.Lie n) : f.Lie n :=
  ⟨x.valᴴ, (mem_skew_iff (f.gram n) x.valᴴ).mpr
    (skew_star f x.val ((mem_skew_iff (f.gram n) x.val).mp x.property))⟩

/-- Restrict the Hilbert--Schmidt product to the matrix Lie algebra.
The action is the bracket and the map is the canonical Lie homomorphism. -/
def lieModel (f : Family) (n : ℕ) :
    Model (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n) dagger := by
  letI : NormedAddCommGroup (Mat n) :=
    Matrix.toMatrixNormedAddCommGroup (Fin n) 1 Matrix.PosDef.one
  letI : InnerProductSpace ℂ (Mat n) :=
    Matrix.toMatrixInnerProductSpace (Fin n) 1 Matrix.PosSemidef.one
  let W := skewAdjointMatricesSubmodule (f.gram n)
  refine {
    V := ↥W
    d := fun x ↦ LieAlgebra.ad ℂ (f.Lie n) x
    q := (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n).toLinearMap
    adj := ?_
    equiv := ?_
  }
  · intro x y z
    change (z.val * (1 : Mat n) * (x.val * y.val - y.val * x.val)ᴴ).trace =
      ((x.valᴴ * z.val - z.val * x.valᴴ) * (1 : Mat n) * y.valᴴ).trace
    rw [mul_one, mul_one]
    exact trace_bracket_adjoint _ _ _
  · intro x y
    exact (LieHom.map_lie (ι ℂ) x (show f.Lie n from y)).trans
      (LieRing.of_associative_ring_bracket _ _)

theorem generator_realized (x : f.Lie n) :
    Realized (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n) dagger (ι ℂ x) :=
  ⟨lieModel f n, x, rfl⟩

end BMSZ.Theory.Paper.JAMS.AdjointSpace
