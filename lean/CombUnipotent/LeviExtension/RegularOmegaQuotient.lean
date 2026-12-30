import CombUnipotent.LeviExtension.FibreInducedIsomorphism

/-! # Induce the quotient equivalence from E -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open Effective

variable {Ω : Type} [Field Ω]

/-- Induce the quotient equivalence from E. -/
theorem regular_omega_quotient {W₀ : Type} [AddCommGroup W₀] [Module Ω W₀]
    (P Q : Submodule Ω W₀) (E : W₀ ≃ₗ[Ω] W₀)
    (hPQ : P.map E.toLinearMap = Q) :
    ∃ w : (W₀ ⧸ P) ≃ₗ[Ω] (W₀ ⧸ Q), ∀ x, w (P.mkQ x) = Q.mkQ (E x) := by
  have hf : Function.Surjective E.toLinearMap := E.surjective
  have hk : LinearMap.ker E.toLinearMap ≤ P := by
    intro x hx
    have hx' : E x = 0 := LinearMap.mem_ker.mp hx
    have hx0 : x = 0 := E.injective (by simpa using hx')
    subst x
    exact P.zero_mem
  obtain ⟨w, hw⟩ := fibre_induced_isomorphism E.toLinearMap hf P Q hk hPQ
  exact ⟨w, fun x => hw x⟩

end BMSZ.Theory.LeviExtension.CompactBase
