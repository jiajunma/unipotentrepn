import CombUnipotent.LeviExtension.TransverseTensorRestrict
import CombUnipotent.LeviExtension.TransverseAwayTensor
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Compose the localization and quotient forgetful equivalences -/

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


/-- Compose the localization and quotient forgetful equivalences. -/
theorem transverse_tensor_comparison (hπ : Function.Surjective (algebraMap P A)) (s : A) [IsLocalization.Away s C] :
    ∃ e : (Ω ⊗[C] N) ≃ₗ[Ω] (Ω ⊗[P] N), ∀ (z : Ω) (n : N), e (z ⊗ₜ[C] n) = z ⊗ₜ[P] n := by
  obtain ⟨e_l, h_l⟩ := transverse_away_tensor A C Ω N s
  obtain ⟨e_q, h_q⟩ := transverse_tensor_restrict P A Ω N hπ
  refine ⟨LinearEquiv.trans e_l e_q, ?_⟩
  intro z n
  rw [LinearEquiv.trans_apply, h_l z n, h_q z n]

end BMSZ.Theory.LeviExtension.Effective
