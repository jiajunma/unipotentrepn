import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Artinian.Module

/-! # A uniform power annihilating a Noetherian module
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem uniform_kill {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (p : R) (h : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0) :
  p ∈ (Module.annihilator R M).radical := by
  let a : ℕ →o Submodule R M :=
    { toFun := fun n => LinearMap.ker (p ^ n • (LinearMap.id : Module.End R M))
      monotone' := by
        intro m n hmn x hx
        change p ^ m • x = 0 at hx
        change p ^ n • x = 0
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmn
        rw [hk, pow_add, mul_comm (p ^ m) (p ^ k), mul_smul, hx, smul_zero] }
  obtain ⟨N, hN⟩ :=
    (monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R M)) a
  refine ⟨N, Module.mem_annihilator.mpr ?_⟩
  intro x
  obtain ⟨n, hn⟩ := h x
  have hxn : x ∈ a n := by
    change p ^ n • x = 0
    exact hn
  have hmem : x ∈ a (max n N) := a.monotone (le_max_left n N) hxn
  have hxN : x ∈ a N := by
    rw [hN (max n N) (le_max_right n N)]
    exact hmem
  exact hxN

end BMSZ.AC.Rees
