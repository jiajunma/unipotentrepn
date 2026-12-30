import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.TotalValue
import CombUnipotent.LeviExtension.EntryPolynomialTower

/-! # The induced algebra structures satisfy the scalar tower condition -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P A C F Ω N : Type) [CommRing P] [CommRing A] [CommRing C]
    [Algebra P A] [Algebra A C] [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup N] [Module P N] [Module A N] [Module C N]
    [IsScalarTower P A N] [IsScalarTower A C N]


/-- The induced algebra structures satisfy the scalar tower condition. -/
theorem transverse_tensor_character (A C F Ω : Type) [CommRing A] [CommRing C] [Algebra A C] [Field F] [Field Ω] [Algebra F Ω] (ψ : C →+* F) :
    letI : Algebra C Ω := ((algebraMap F Ω).comp ψ).toAlgebra
    letI : Algebra A Ω := (((algebraMap F Ω).comp ψ).comp (algebraMap A C)).toAlgebra
    IsScalarTower A C Ω := by
  letI : Algebra C Ω := ((algebraMap F Ω).comp ψ).toAlgebra
  letI : Algebra A Ω := (((algebraMap F Ω).comp ψ).comp (algebraMap A C)).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro a
  rfl

end BMSZ.Theory.LeviExtension.Effective
