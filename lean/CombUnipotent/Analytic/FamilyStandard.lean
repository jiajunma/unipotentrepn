import CombUnipotent.Analytic.FamilyModel
import CombUnipotent.Analytic.MatrixRaising

/-! # Principal strings, evaluation and sign tuples in a product -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} (n : ι → ℕ)

/-- The standard neutral element, using the dimension in each factor. -/
def familyPrincipal : FamilyAlgebra n := fun i => matrixPrincipal (n i)

/-- One standard raising operator in each factor. -/
def familyRaising : FamilyAlgebra n := fun i => matrixRaising (n i)

/-- The lowering matrices on the same strings. -/
def familyLowering : FamilyAlgebra n := fun i => matrixLowering (n i)

/-- A tuple of scalar signs, recorded by exponents. In a zero-dimensional
factor both choices give the same unit. -/
def familySigns (k : ι → ℕ) : (FamilyAlgebra n)ˣ :=
  familyUnits n (fun i => (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ k i)

/-- Evaluation as a unital complex algebra map. -/
def familyAlgAt (i : ι) : FamilyAlgebra n →ₐ[ℂ] Matrix (Fin (n i)) (Fin (n i)) ℂ where
  toFun x := x i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

end BMSZ.Counting.Analytic
