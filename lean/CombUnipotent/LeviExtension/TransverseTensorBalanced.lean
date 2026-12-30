import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange

/-! # Balancing after lifting scalars proves compatibility -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P A Ω N : Type) [CommRing P] [CommRing A] [Field Ω] [Algebra P A]
    [Algebra P Ω] [Algebra A Ω] [IsScalarTower P A Ω]
    [AddCommGroup N] [Module P N] [Module A N] [IsScalarTower P A N]


/-- Balancing after lifting scalars proves compatibility. -/
theorem transverse_tensor_balanced (hπ : Function.Surjective (algebraMap P A)) : TensorProduct.CompatibleSMul P A Ω N := by
  constructor
  intro a z n
  obtain ⟨s, rfl⟩ := hπ a
  simp only [IsScalarTower.algebraMap_smul A]
  exact TensorProduct.smul_tmul s z n

end BMSZ.Theory.LeviExtension.Effective
