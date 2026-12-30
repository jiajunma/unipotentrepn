import CombUnipotent.LeviExtension.FibreTensorEquivalence
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Base change preserves the fibre finrank -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω A N : Type) [Field Ω] [Algebra ℂ Ω] [CommRing A] [Algebra ℂ A]
    [Algebra A Ω] [IsScalarTower ℂ A Ω]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]


/-- Base change preserves the fibre finrank. -/
theorem fibre_rank_base_change (χ : A →ₐ[ℂ] ℂ)
    (hχ : ∀ a : A, algebraMap A Ω a = algebraMap ℂ Ω (χ a)) :
    finrank Ω (Ω ⊗[A] N) =
      finrank ℂ (N ⧸ (RingHom.ker χ.toRingHom • (⊤ : Submodule A N))) := by
  obtain ⟨e, he⟩ := fibre_tensor_equivalence Ω A N χ hχ
  calc
    finrank Ω (Ω ⊗[A] N) =
        finrank Ω (Ω ⊗[ℂ] (N ⧸ (RingHom.ker χ.toRingHom • (⊤ : Submodule A N)))) :=
      LinearEquiv.finrank_eq e
    _ = finrank ℂ (N ⧸ (RingHom.ker χ.toRingHom • (⊤ : Submodule A N))) :=
      Module.finrank_baseChange

end BMSZ.Theory.LeviExtension.Effective
