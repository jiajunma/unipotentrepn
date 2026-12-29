import CombUnipotent.Theory.JAMSRealPairExtension

/-! # Complex extension of the tangent Lie action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Complex extension of a real action in the specified coordinates. -/
def extendedLie {R : Type} [LieRing R] [LieAlgebra ℝ R]
    {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {M : Type} [LieRing M] [LieAlgebra ℂ M]
    (i : R →+ L) (d : R →+ M) (hi : Function.Bijective (pairExpansion i))
    (his : ∀ (a : ℝ) (x : R), i (a • x) = (a : ℂ) • i x)
    (hds : ∀ (a : ℝ) (x : R), d (a • x) = (a : ℂ) • d x)
    (hib : ∀ x y : R, i ⁅x,y⁆ = ⁅i x,i y⁆)
    (hdb : ∀ x y : R, d ⁅x,y⁆ = ⁅d x,d y⁆) : L →ₗ⁅ℂ⁆ M where
  toFun := pairExtension i d hi
  map_add' := pair_extension_add i d hi
  map_smul' := pair_extension_smul i d hi his hds
  map_lie' := fun {x y} ↦ pair_extension_lie i d hi hib hdb x y

end BMSZ.Theory.Paper.JAMS.Family
