import CombUnipotent.AC.ReesAxis

/-! # Surjectivity onto a subquotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R : Type} [Ring R]

theorem onto_layer {M D : Type} [AddCommGroup M] [Module R M] [AddCommGroup D] [Module R D]
    (U V : Submodule R M)
    (f : D →ₗ[R] V)
    (h : ∀ x ∈ V, ∃ y, x - (f y).val ∈ U) :
  Function.Surjective ((U.comap V.subtype).mkQ.comp f) := by
  intro q
  obtain ⟨x, rfl⟩ := (U.comap V.subtype).mkQ_surjective q
  obtain ⟨y, hy⟩ := h x.val x.property
  refine ⟨y, ?_⟩
  change (U.comap V.subtype).mkQ (f y) = (U.comap V.subtype).mkQ x
  rw [← sub_eq_zero, ← map_sub]
  apply (LinearMap.mem_ker (f := (U.comap V.subtype).mkQ)).mp
  rw [Submodule.ker_mkQ]
  change (f y).val - x.val ∈ U
  rw [← neg_sub]
  exact U.neg_mem hy

end BMSZ.AC.Rees
