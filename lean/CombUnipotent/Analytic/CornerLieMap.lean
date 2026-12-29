import CombUnipotent.Analytic.UnitCornerLinear

/-! # The corner inclusion of Lie algebras -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

/-- The corner inclusion as a Lie map. The associated ring map need not be unital. -/
def unitCornerLie (R : Type*) [NormedRing R] [NormedAlgebra ℂ R] :
    R →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) R where
  toFun := unitCorner
  map_add' := unit_corner_add
  map_smul' := unit_corner_smul
  map_lie' := fun {x y} => unit_corner_bracket x y

end BMSZ.Counting.Analytic
