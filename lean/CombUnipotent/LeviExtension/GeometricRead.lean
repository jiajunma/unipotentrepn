import CombUnipotent.LeviExtension.EffectiveEntry

/-! # The extension-linear reading of a complex matrix coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {X Y Ω : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [Field Ω] [Algebra ℂ Ω]

/-- The extension-linear reading of a complex matrix coordinate. -/
def geometricRead (Ω : Type) [Field Ω] [Algebra ℂ Ω] (l : Dual ℂ X) :
    (Ω ⊗[ℂ] X) →ₗ[Ω] Ω where
  toFun := read l
  map_add' := (read l).map_add
  map_smul' u v := read_smul l u v

end BMSZ.Theory.LeviExtension.CompactBase
