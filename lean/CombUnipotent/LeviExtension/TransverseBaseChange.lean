import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange

/-! # The ring homomorphism makes F a C-algebra compatible with Ω -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (C F Ω N : Type) [CommRing C] [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup N] [Module C N]


/-- The ring homomorphism makes F a C-algebra compatible with Ω. -/
theorem transverse_base_change (ψ : C →+* F) [Algebra C Ω]
    (hψ : ∀ c : C, algebraMap C Ω c = algebraMap F Ω (ψ c)) :
    letI : Algebra C F := ψ.toAlgebra; IsScalarTower C F Ω := by
  letI : Algebra C F := ψ.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro c
  exact hψ c

end BMSZ.Theory.LeviExtension.Effective
