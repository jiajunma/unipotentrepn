import CombUnipotent.LeviExtension.ParameterCompleteRegular
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Transfer scalar regularity along the quotient base-change equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- Transfer scalar regularity along the quotient base-change equivalence. -/
theorem parameter_complete_projection [Algebra A B]
    (hJ : J ≤ Module.annihilator B (B ⊗[A] M))
    (h : ∀ x : B ⊗[A] M, algebraMap A B a • x = 0 → x = 0) :
    ∀ x : (B ⧸ J) ⊗[A] M, Ideal.Quotient.mk J (algebraMap A B a) • x = 0 → x = 0 := by
  obtain ⟨e⟩ := parameter_descent_quotient hJ
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange A B (B ⧸ J) (B ⧸ J) M
  let f : ((B ⧸ J) ⊗[A] M) ≃ₗ[B] (B ⊗[A] M) :=
    (c.symm.restrictScalars B).trans e
  have hT := parameter_descent_equiv f h
  intro x hx
  apply hT x
  rw [← algebraMap_smul (B ⧸ J) (algebraMap A B a) x]
  have hq : algebraMap B (B ⧸ J) (algebraMap A B a) =
      Ideal.Quotient.mk J (algebraMap A B a) := by
    simp
  rw [hq]
  exact hx

end BMSZ.Theory.LeviExtension.Effective
