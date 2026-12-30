import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic

/-! # Relations after reduction modulo a regular scalar -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

/-- Every relation divisible in the source is divisible in the kernel by regularity on the target. -/
theorem injective_mod_scalar {R N M : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] {I : Ideal R} {s : R}
    (f : N →ₗ[R] M) (hs : s ∈ I) (hi : I ≤ Ideal.jacobson ⊥)
    [IsNoetherian R N] (hr : ∀ y : M, s • y = 0 → y = 0)
    (h : ∀ x : N, f x = 0 → ∃ y : N, x = s • y) :
  Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I f.ker (IsNoetherian.noetherian _) ?_ hi
  intro x hx
  obtain ⟨y, hxy⟩ := h x (LinearMap.mem_ker.mp hx)
  have hy : y ∈ f.ker := by
    apply LinearMap.mem_ker.mpr
    apply hr
    rw [← map_smul f s y, ← hxy]
    exact LinearMap.mem_ker.mp hx
  rw [hxy]
  exact Submodule.smul_mem_smul hs hy

end BMSZ.Orbit.Eigenflag
