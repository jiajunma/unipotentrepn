import CombUnipotent.AC.OrbitReading

/-! # Vanishing on a quotient
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] (J : Submonoid R) {M : Type} [AddCommGroup M] [Module R M] (U : Submodule R M)

theorem vanish_quot (h : ∀ x : M, ∃ r ∈ J, r • x = 0) :
  ∀ x : M ⧸ U, ∃ r ∈ J, r • x = 0 := by
  intro x
  obtain ⟨y, rfl⟩ := U.mkQ_surjective x
  obtain ⟨r, hr, hy⟩ := h y
  exact ⟨r, hr, by rw [← map_smul, hy, map_zero]⟩

end BMSZ.AC.Orbit
