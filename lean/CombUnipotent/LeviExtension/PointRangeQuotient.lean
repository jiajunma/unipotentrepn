import Mathlib.LinearAlgebra.Isomorphisms

/-! # The quotient map from the given presentation of the kernel -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {Ω M U : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup U] [Module Ω U]

/-- The equivalence for a given subspace of relations, with its exact
value on each representative. -/
theorem point_range_quotient (e : M →ₗ[Ω] U) (he : Function.Surjective e)
    (P : Submodule Ω M) (hk : LinearMap.ker e = P) :
    ∃ w : (M ⧸ P) ≃ₗ[Ω] U, ∀ x : M, w (P.mkQ x) = e x := by
  refine ⟨(Submodule.quotEquivOfEq P _ hk.symm).trans
    (e.quotKerEquivOfSurjective he), fun x ↦ ?_⟩
  exact LinearMap.quotKerEquivOfSurjective_apply_mk e he x

end BMSZ.Theory.LeviExtension.CompactBase
