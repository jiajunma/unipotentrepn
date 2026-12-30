import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalValue
import CombUnipotent.LeviExtension.EntryPolynomialTower

/-! # Compatibility gives the scalar tower over P, A, and Ω -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P A C F Ω N : Type) [CommRing P] [CommRing A] [CommRing C]
    [Algebra P A] [Algebra A C] [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup N] [Module P N] [Module A N] [Module C N]
    [IsScalarTower P A N] [IsScalarTower A C N]


/-- Compatibility gives the scalar tower over P, A, and Ω. -/
theorem transverse_point_algebra (ψ : C →+* F) (α : P →+* Ω)
    (hα : ∀ p : P, algebraMap F Ω (ψ (algebraMap A C (algebraMap P A p))) = α p) :
    letI : Algebra P Ω := α.toAlgebra
    letI : Algebra A Ω :=
      (((algebraMap F Ω).comp ψ).comp (algebraMap A C)).toAlgebra
    IsScalarTower P A Ω := by
  letI : Algebra P Ω := α.toAlgebra
  letI : Algebra A Ω :=
    (((algebraMap F Ω).comp ψ).comp (algebraMap A C)).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro p
  exact (hα p).symm

end BMSZ.Theory.LeviExtension.Effective
