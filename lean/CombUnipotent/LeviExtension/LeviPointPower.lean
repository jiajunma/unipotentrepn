import CombUnipotent.LeviExtension.GeometricConjugationMultiply
import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularPointScalar
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOperatorApply

/-! # Powers commute with pointwise conjugation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G W Ω : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}


/-- Powers commute with pointwise conjugation. -/
theorem levi_point_power (r : G → (W ≃ₗ[ℂ] W)) (e : End ℂ W) (n : ℕ) :
    (fun g : G ↦ (r g).conj.toLinearMap e) ^ n =
      fun g : G ↦ (r g).conj.toLinearMap (e ^ n) := by
  funext g
  rw [Pi.pow_apply]
  exact (map_pow ((r g).conjAlgEquiv ℂ) e n).symm

end BMSZ.Theory.LeviExtension.CompactBase
