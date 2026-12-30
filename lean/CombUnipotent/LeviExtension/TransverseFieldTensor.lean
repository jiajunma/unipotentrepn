import CombUnipotent.LeviExtension.TransverseBaseChange
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # The middle field can be cancelled by base change -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (C F Ω N : Type) [CommRing C] [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup N] [Module C N]


/-- The middle field can be cancelled by base change. -/
theorem transverse_field_tensor (ψ : C →+* F) [Algebra C Ω]
    (hψ : ∀ c : C, algebraMap C Ω c = algebraMap F Ω (ψ c)) :
    letI : Algebra C F := ψ.toAlgebra;
    ∃ e : (Ω ⊗[F] (F ⊗[C] N)) ≃ₗ[Ω] (Ω ⊗[C] N),
      (∀ (z : Ω) (t : F) (n : N), e (z ⊗ₜ[F] (t ⊗ₜ[C] n)) = (t • z) ⊗ₜ[C] n) ∧
      ∀ (z : Ω) (n : N), e.symm (z ⊗ₜ[C] n) = z ⊗ₜ[F] ((1:F) ⊗ₜ[C] n) := by
  letI : Algebra C F := ψ.toAlgebra
  haveI : IsScalarTower C F Ω :=
    transverse_base_change (C := C) (F := F) (Ω := Ω) (ψ := ψ) (hψ := hψ)
  refine ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange C F Ω Ω N, ?_, ?_⟩
  · intro z t n
    apply TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul
  · intro z n
    apply TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul

end BMSZ.Theory.LeviExtension.Effective
