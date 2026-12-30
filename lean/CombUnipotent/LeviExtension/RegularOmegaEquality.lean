import CombUnipotent.LeviExtension.FibreInducedIsomorphism

/-! # The two submodule inclusions give equality under the linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open Effective

variable {Ω : Type} [Field Ω]

/-- The two submodule inclusions give equality under the linear equivalence. -/
theorem regular_omega_equality (W₀ : Type) [AddCommGroup W₀] [Module Ω W₀]
    (P Q : Submodule Ω W₀) (E : W₀ ≃ₗ[Ω] W₀)
    (h : P.map E.toLinearMap ≤ Q)
    (k : Q.map E.symm.toLinearMap ≤ P) :
    P.map E.toLinearMap = Q := by
  refine le_antisymm h ?_
  intro y hy
  have hx : E.symm y ∈ Q.map E.symm.toLinearMap := ⟨y, hy, rfl⟩
  have hxP : E.symm y ∈ P := k hx
  exact ⟨E.symm y, hxP, E.apply_symm_apply y⟩

end BMSZ.Theory.LeviExtension.CompactBase
