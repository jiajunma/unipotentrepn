import CombUnipotent.LeviExtension.MeanCompact
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Applying a scalar functional to every linear coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {H U : Type} [AddCommGroup U] [Module ℂ U]

/-- Coordinatewise application of the scalar functional has values in
the algebraic double dual before a finite-span condition is imposed. -/
def doubleDualMean (R : Dual ℂ (H → ℂ)) :
    (H → U) →ₗ[ℂ] Dual ℂ (Dual ℂ U) where
  toFun y :=
    { toFun := fun l ↦ R (fun h ↦ l (y h))
      map_add' := fun l m ↦ by
        rw [← map_add]
        rfl
      map_smul' := fun c l ↦ by
        rw [RingHom.id_apply, ← map_smul]
        rfl }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro l
    change R (fun h ↦ l (x h + y h)) = R (fun h ↦ l (x h)) + R (fun h ↦ l (y h))
    rw [← map_add]
    exact congrArg R (funext fun h ↦ map_add l _ _)
  map_smul' := by
    intro c y
    apply LinearMap.ext
    intro l
    change R (fun h ↦ l (c • y h)) = c • R (fun h ↦ l (y h))
    rw [← map_smul]
    exact congrArg R (funext fun h ↦ map_smul l _ _)

end BMSZ.Theory.LeviExtension.CompactBase
