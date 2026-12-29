import CombUnipotent.LeviExtension.LiftCompact
import CombUnipotent.AC.ReesPlaneTypes

/-! # Restricting the entire compact group to a stable lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open scoped Classical

variable {G Y : Type} [Group G] [AddCommGroup Y] [Module Plane Y]
    (ρ : G →* End Plane Y) {P : Submodule Plane Y} (hr : Stable ρ P)

def latticeUnit : G →* (End Plane P)ˣ :=
  MonoidHom.toHomUnits
    ({ toFun := fun g ↦ (ρ g).restrict (hr g)
       map_one' := by
         apply LinearMap.ext
         intro z
         apply Subtype.ext
         change ρ 1 z.val = z.val
         rw [map_one]; rfl
       map_mul' := by
         intro g k
         apply LinearMap.ext
         intro z
         apply Subtype.ext
         change ρ (g*k) z.val = ρ g (ρ k z.val)
         rw [map_mul]; rfl } : G →* End Plane P)

theorem latticeUnit_apply (g : G) (y : P) :
    ((latticeUnit ρ hr g : End Plane P) y).val = ρ g y.val := rfl

end BMSZ.AC.Rees
