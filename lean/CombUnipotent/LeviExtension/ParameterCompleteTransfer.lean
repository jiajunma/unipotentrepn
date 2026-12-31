import CombUnipotent.LeviExtension.ParameterCompleteCancel
import CombUnipotent.LeviExtension.ParameterCompleteTensor
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Regularity transfers through the base-change equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Regularity transfers through the base-change equivalence. -/
theorem parameter_complete_transfer [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B] [Module.Flat R B] (hs : Function.Surjective (algebraMap A R)) (hk : RingHom.ker (algebraMap A R) ≤ Module.annihilator A M) (ha : ∀ x : M, a • x = 0 → x = 0) : ∀ x : B ⊗[A] M, algebraMap A B a • x = 0 → x = 0 := by
  have h₂ := parameter_complete_tensor (B := B) hs hk ha
  have h₃ := parameter_complete_cancel h₂
  intro x hx
  apply h₃ x
  rw [← IsScalarTower.algebraMap_apply A R B a]
  exact hx

end BMSZ.Theory.LeviExtension.Effective
