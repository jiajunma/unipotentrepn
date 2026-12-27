import CombUnipotent.Analysis.IntegralInfinitesimalFixed
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Base change by the two quotient rings, with explicit representatives -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

open scoped TensorProduct
variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R A] [Algebra S A] [SMulCommClass R S A]

def tensor_fibre (I : Ideal R) (J : Ideal S) :
    A ⧸ (I.map (algebraMap R A) ⊔ J.map (algebraMap S A)) ≃+*
    (S ⧸ J) ⊗[S] (A ⊗[R] (R ⧸ I)) := by
  let K := I.map (algebraMap R A)
  let E : (A ⧸ K) ≃ₐ[S] (A ⊗[R] (R ⧸ I)) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).restrictScalars S
  let E' := Algebra.TensorProduct.congr (R := S) (S := S ⧸ J)
    (AlgEquiv.refl (A₁ := S ⧸ J)) E
  refine ((DoubleQuot.quotQuotEquivQuotSup K (J.map (algebraMap S A))).symm.trans
    (Ideal.quotEquivOfEq ?_)).trans
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor (A ⧸ K) J).toRingEquiv.trans E'.toRingEquiv)
  rw [Ideal.map_map,IsScalarTower.algebraMap_eq S A (A ⧸ K)]
  rfl

theorem tensor_fibre_mk (I : Ideal R) (J : Ideal S) (x : A) :
    tensor_fibre I J (Ideal.Quotient.mk _ x) = 1 ⊗ₜ[S] (x ⊗ₜ[R] (1 : R ⧸ I)) := by
  rfl

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
