import CombUnipotent.LeviExtension.ChartParameterTower
import CombUnipotent.LeviExtension.ChartParameterKernel
import CombUnipotent.LeviExtension.ParameterCompleteTransfer
import CombUnipotent.LeviExtension.ParameterCompleteProjection
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # A parameter regular on M remains regular after both base changes -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}
    {π : A →+* R} {δ : A →+* B}

/-- A parameter regular on M remains regular after both base changes. -/
theorem chart_parameter_regular [Algebra R B]
    (hc : ∀ x, δ x = algebraMap R B (π x)) [Module.Flat R B]
    (hs : Function.Surjective π)
    (hk : RingHom.ker π ≤ Module.annihilator A M)
    (hJ : J ≤ Ideal.map δ (Module.annihilator A M))
    (ha : ∀ x : M, a • x = 0 → x = 0) :
    letI : Algebra A (B ⧸ J) := ((Ideal.Quotient.mk J).comp δ).toAlgebra;
    letI : Module A (B ⧸ J) := Algebra.toModule;
    ∀ x : (B ⧸ J) ⊗[A] M, Ideal.Quotient.mk J (δ a) • x = 0 → x = 0 := by
  letI : Algebra A R := π.toAlgebra
  letI : Algebra A B := δ.toAlgebra
  letI : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq fun x => hc x
  have h : ∀ y : B ⊗[A] M, algebraMap A B a • y = 0 → y = 0 :=
    parameter_complete_transfer (R := R) (B := B) hs hk ha
  have hJ' : J ≤ Module.annihilator B (B ⊗[A] M) :=
    hJ.trans (chart_parameter_kernel (B := B))
  have hp := parameter_complete_projection hJ' h
  letI : Algebra A (B ⧸ J) := ((Ideal.Quotient.mk J).comp δ).toAlgebra
  letI : Module A (B ⧸ J) := Algebra.toModule
  exact hp

end BMSZ.Theory.LeviExtension.Effective
