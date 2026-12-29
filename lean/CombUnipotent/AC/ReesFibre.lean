import CombUnipotent.AC.ReesTorsion

/-! # The last fibre of a one-parameter module
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M)

/-- The natural map obtained by killing power torsion and reducing modulo the parameter. -/
def reduce : M →ₗ[R] ((M ⧸ torsion f) ⧸ (clean f).range) :=
  (clean f).range.mkQ.comp (torsion f).mkQ

theorem reduce_surjective : Function.Surjective (reduce f) :=
  (clean f).range.mkQ_surjective.comp (torsion f).mkQ_surjective

theorem reduce_zero (x : M) :
    reduce f x = 0 ↔ ∃ y, x - f y ∈ torsion f := by
  change (clean f).range.mkQ ((torsion f).mkQ x) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := (torsion f).mkQ_surjective z
    refine ⟨y, ?_⟩
    change (torsion f).mkQ (f y) = (torsion f).mkQ x at hz
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hz, sub_self]
  · rintro ⟨y, hy⟩
    refine ⟨(torsion f).mkQ y, ?_⟩
    change (torsion f).mkQ (f y) = (torsion f).mkQ x
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub] at hy
    exact (sub_eq_zero.mp hy).symm

end BMSZ.AC.Rees
