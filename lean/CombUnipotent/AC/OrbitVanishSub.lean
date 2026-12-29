import CombUnipotent.AC.OrbitReading

/-! # Vanishing on a submodule
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] (J : Submonoid R) {M : Type} [AddCommGroup M] [Module R M] (U : Submodule R M)

theorem vanish_sub (h : ∀ x : M, ∃ r ∈ J, r • x = 0) :
  ∀ x : U, ∃ r ∈ J, r • x = 0 := by
  intro x
  obtain ⟨r, hrJ, hr⟩ := h (x : M)
  refine ⟨r, hrJ, ?_⟩
  apply Subtype.ext
  change r • (x : M) = 0
  exact hr

end BMSZ.AC.Orbit
