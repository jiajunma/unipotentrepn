import CombUnipotent.LeviExtension.CovariantModule

/-! # Evaluation of a regular covariant at the identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Evaluation at the distinguished point before quotienting the module. -/
def covariantEvaluation (hl : H ≤ levi s E) (D : H → End ℂ U) :
    covariantModule hE hl D →ₗ[ℂ] U where
  toFun x := x.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BMSZ.Theory.LeviExtension.CompactBase
