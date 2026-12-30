import CombUnipotent.LeviExtension.TransverseTensorComparison
import CombUnipotent.LeviExtension.TransverseFieldRank
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Base change and field extension preserve the rank -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P A C F Ω N : Type) [CommRing P] [CommRing A] [CommRing C]
    [Algebra P A] [Algebra A C] [Field F] [Field Ω] [Algebra F Ω]
    [Algebra P Ω] [Algebra A Ω] [Algebra C Ω] [IsScalarTower P A Ω] [IsScalarTower A C Ω]
    [AddCommGroup N] [Module P N] [Module A N] [Module C N]
    [IsScalarTower P A N] [IsScalarTower A C N]


/-- Base change and field extension preserve the rank. -/
theorem transverse_away_rank (hπ : Function.Surjective (algebraMap P A)) (s : A)
    [IsLocalization.Away s C] (ψ : C →+* F)
    (hψ : ∀ c : C, algebraMap C Ω c = algebraMap F Ω (ψ c)) :
    puncture_rank N ψ = finrank Ω (Ω ⊗[P] N) := by
  obtain ⟨e, _⟩ := transverse_tensor_comparison P A C Ω N hπ s
  exact (transverse_field_rank C F Ω N ψ hψ).trans e.finrank_eq

end BMSZ.Theory.LeviExtension.Effective
