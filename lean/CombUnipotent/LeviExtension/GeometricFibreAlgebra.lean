import CombUnipotent.LeviExtension.CharacterTensorExtend
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-! # The algebra supplied by f makes A into a scalar tower between ℂ and B -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (f : A →ₐ[ℂ] B) (x : A →ₐ[ℂ] Ω)

/-- The algebra supplied by f makes A into a scalar tower between ℂ and B. -/
theorem geometric_fibre_algebra :
    letI : Algebra A B := f.toRingHom.toAlgebra
    IsScalarTower ℂ A B := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro c
  exact (f.commutes c).symm

end BMSZ.Theory.LeviExtension.Effective
