import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.Basic
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Finite type is preserved by base change from A to Ω -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

/-- Finite type is preserved by base change from A to Ω. -/
theorem character_tensor_finite {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    [Algebra A B] [Algebra A Ω] [IsScalarTower ℂ A B]
    [Algebra.FiniteType ℂ B] :
    Algebra.FiniteType Ω (Ω ⊗[A] B) := by
  letI : Algebra.FiniteType A B :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ A B
  exact Algebra.FiniteType.baseChange (R := A) (A := B) Ω

end BMSZ.Theory.LeviExtension.Effective
