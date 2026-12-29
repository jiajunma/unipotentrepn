import CombUnipotent.AC.ReesLatticeRelations

/-! # The central parameter action on a plane lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open scoped Classical

variable {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [IsScalarTower ℂ Plane Y] (P : Submodule Plane Y)

def latticePlane : Plane →ₐ[ℂ] End Plane P :=
  IsScalarTower.toAlgHom ℂ Plane (End Plane P)

theorem latticePlane_apply (r : Plane) (y : P) : latticePlane P r y = r • y := rfl

theorem latticePlane_commute (r : Plane) (x : End Plane P) :
    Commute (latticePlane P r) x := Algebra.commutes r x

end BMSZ.AC.Rees
