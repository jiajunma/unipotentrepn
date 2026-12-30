import CombUnipotent.LeviExtension.FibreInducedIsomorphism
import CombUnipotent.LeviExtension.FibreDifferenceSurjective
import CombUnipotent.LeviExtension.FibreReindex

/-! # The quotient comparison also holds after a surjective change of coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- The quotient comparison also holds after a surjective change of coordinates. -/
theorem fibre_linear_reduction
    (e : M →ₗ[Ω] Z) (he : Function.Surjective e)
    (f : I → J) (hf : Function.Surjective f)
    (A : I → End Ω M) (B : J → End Ω Z)
    (hk : LinearMap.ker e ≤ ⨆ i, LinearMap.range (A i))
    (h : ∀ i x, e (A i x) = B (f i) (e x)) :
    ∃ w : (M ⧸ (⨆ i, LinearMap.range (A i))) ≃ₗ[Ω]
        (Z ⧸ (⨆ j, LinearMap.range (B j))),
      ∀ x : M,
        w (Submodule.mkQ (⨆ i, LinearMap.range (A i)) x) =
          Submodule.mkQ (⨆ j, LinearMap.range (B j)) (e x) := by
  refine fibre_induced_isomorphism e he (⨆ i, LinearMap.range (A i))
    (⨆ j, LinearMap.range (B j)) hk ?_
  exact (fibre_difference_surjective e he A (fun i ↦ B (f i)) h).trans
    (fibre_reindex f hf B)

end BMSZ.Theory.LeviExtension.Effective
