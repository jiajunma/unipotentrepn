import CombUnipotent.LeviExtension.FibreInducedIsomorphism
import CombUnipotent.LeviExtension.FibreRelationsMap

/-! # A family of relations over a surjection determines the quotient on representatives -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- A family of relations over a surjection determines the quotient on representatives. -/
theorem fibre_relations_quotient
    (e : M →ₗ[Ω] Z) (he : Function.Surjective e)
    (A : I → M → M) (B : I → Z → Z)
    (P : Submodule Ω M)
    (hP : P = Submodule.span Ω (Set.range fun v : I × M ↦ A v.1 v.2))
    (hk : LinearMap.ker e ≤ P)
    (h : ∀ i x, e (A i x) = B i (e x)) :
    let R := Submodule.span Ω (Set.range fun v : I × Z ↦ B v.1 v.2)
    ∃ w : (M ⧸ P) ≃ₗ[Ω] (Z ⧸ R), ∀ x, w (P.mkQ x) = R.mkQ (e x) := by
  intro R
  apply fibre_induced_isomorphism e he P R hk
  rw [hP]
  exact fibre_relations_map e he A B h

end BMSZ.Theory.LeviExtension.Effective
