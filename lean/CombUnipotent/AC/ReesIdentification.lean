import CombUnipotent.AC.ReesIterated
import CombUnipotent.AC.ReesKernel

/-! # Realization of the last fibre as the saturated quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (s t : End R M) (h : Commute s t)

/-- Equivalence respecting every operator of the coefficient ring. -/
theorem fibre_equiv :
    Nonempty ((((M ⧸ t.range) ⧸ torsion (onAxis s t h)) ⧸
      (clean (onAxis s t h)).range) ≃ₗ[R] layer (denominator s t) ⊤) := by
  let e : M ≃ₗ[R] (⊤ : Submodule R M) := Submodule.topEquiv.symm
  let U := denominator s t
  let V : Submodule R M := ⊤
  refine quotient_iso (specialize s t h) ((U.comap V.subtype).mkQ.comp e.toLinearMap)
    (specialize_surjective s t h) ((U.comap V.subtype).mkQ_surjective.comp e.surjective) ?_
  intro x
  change specialize s t h x = 0 ↔ (U.comap V.subtype).mkQ (e x) = 0
  rw [specialize_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

end BMSZ.AC.Rees
