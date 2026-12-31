import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.RegularPointTensor

/-! # Composition of algebra homomorphisms commutes with tensor extension on W -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G U W B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [CommRing B] [Algebra ℂ B] {A : Subalgebra ℂ (G → ℂ)}
    (i : A →ₐ[ℂ] B) (T : G → U →ₗ[ℂ] W)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω)

/-- Composition of algebra homomorphisms commutes with tensor extension on W. -/
theorem geometric_motion_composition {G : Type} {W : Type} {B : Type}
    [AddCommGroup W] [Module ℂ W] [CommRing B] [Algebra ℂ B]
    {A : Subalgebra ℂ (G → ℂ)} (i : A →ₐ[ℂ] B)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω)
    (X : A ⊗[ℂ] W) :
    w.toLinearMap.rTensor W (i.toLinearMap.rTensor W X) =
      (w.comp i).toLinearMap.rTensor W X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a u => simp
  | add x y hx hy => simp [hx, hy]

end BMSZ.Theory.LeviExtension.CompactBase
