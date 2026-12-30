import CombUnipotent.LeviExtension.GeometricRead

/-! # Base change commutes with geometric read -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {X Y Ω : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [Field Ω] [Algebra ℂ Ω]

/-- Base change commutes with geometric read. -/
theorem geometric_read_base_change (R : X →ₗ[ℂ] Y) (l : Dual ℂ Y) (x : Ω ⊗[ℂ] X) :
    geometricRead Ω l (R.baseChange Ω x) = read (l.comp R) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a u =>
      rw [LinearMap.baseChange_tmul]
      change read l (a ⊗ₜ[ℂ] R u) = read (l.comp R) (a ⊗ₜ[ℂ] u)
      simp only [read_pure, LinearMap.comp_apply]
  | add x y hx hy =>
      simp only [map_add, hx, hy]

end BMSZ.Theory.LeviExtension.CompactBase
