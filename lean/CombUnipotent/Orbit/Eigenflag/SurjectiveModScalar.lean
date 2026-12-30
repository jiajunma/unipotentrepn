import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic

/-! # Generation after reduction modulo a scalar -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- Nakayama lifts generation modulo the scalar to the finite target module. -/
theorem surjective_mod_scalar {R N M : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] {I : Ideal R} {s : R}
    (f : N →ₗ[R] M) (hs : s ∈ I) (hi : I ≤ Ideal.jacobson ⊥)
    [Module.Finite R M] (h : ∀ z : M, ∃ (x : N) (y : M), z = f x + s • y) :
  Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hi
  intro z _
  obtain ⟨x, y, rfl⟩ := h z
  exact Submodule.add_mem_sup ⟨x, rfl⟩
    (Submodule.smul_mem_smul hs (show y ∈ (⊤ : Submodule R M) from trivial))

end BMSZ.Orbit.Eigenflag
