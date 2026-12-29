import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.LieImages
import CombUnipotent.Analytic.PrincipalWitness
import CombUnipotent.Analytic.MatrixGrading

/-! # Finite products of matrix algebras and their unit groups -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*}

/-- A family of square complex matrices, with coordinatewise multiplication. -/
abbrev FamilyAlgebra (n : ι → ℕ) :=
  ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ

variable (n : ι → ℕ)

/-- Evaluation on the group of units. The inverse is evaluated at the same index. -/
def familyUnitAt (i : ι) :
    (FamilyAlgebra n)ˣ →* (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ where
  toFun u := ⟨u.val i, u.inv i, congrFun u.val_inv i, congrFun u.inv_val i⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

/-- Assemble invertible matrices without putting conditions on their sizes. -/
def familyUnits (u : ∀ i, (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) :
    (FamilyAlgebra n)ˣ where
  val i := (u i).val
  inv i := (u i).inv
  val_inv := funext fun i => (u i).val_inv
  inv_val := funext fun i => (u i).inv_val

/-- Evaluation on the commutator Lie algebra of the product. -/
def familyLieAt [Fintype ι] (i : ι) :
    FamilyAlgebra n →ₗ⁅ℂ⁆ Matrix (Fin (n i)) (Fin (n i)) ℂ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {_ _} => rfl

end BMSZ.Counting.Analytic
