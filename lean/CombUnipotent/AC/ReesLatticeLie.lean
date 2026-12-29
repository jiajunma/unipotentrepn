import CombUnipotent.LeviExtension.LiftLieSpan
import CombUnipotent.AC.ReesPlaneTypes

/-! # Restricting the scaled Lie operators to the enlarged compact lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open scoped Classical

variable {Y L : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [IsScalarTower ℂ Plane Y] [AddCommGroup L] [Module ℂ L]
    (D : L →ₗ[ℂ] End Plane Y) {P : Submodule Plane Y} (hd : Preserves D P)

def latticeLie : L →ₗ[ℂ] End Plane P where
  toFun x := (D x).restrict (hd x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change D (x+y) z.val = D x z.val + D y z.val
    rw [map_add]; rfl
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change D (r • x) z.val = r • D x z.val
    rw [map_smul]; rfl

theorem latticeLie_apply (x : L) (y : P) :
    (latticeLie D hd x y).val = D x y.val := rfl

end BMSZ.AC.Rees
