import CombUnipotent.LeviExtension.FibreInducedIsomorphism
import CombUnipotent.LeviExtension.FibreDifferenceSurjective

/-! # Intertwining two families of operators identifies their fibre quotients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- Intertwining two families of operators identifies their fibre quotients. -/
theorem fibre_reduction
    (e : M →ₗ[Ω] Z) (he : Function.Surjective e)
    (A : I → End Ω M) (B : I → End Ω Z)
    (hk : LinearMap.ker e ≤ ⨆ i, LinearMap.range (A i))
    (h : ∀ i x, e (A i x) = B i (e x)) :
    ∃ w : (M ⧸ (⨆ i, LinearMap.range (A i))) ≃ₗ[Ω]
        (Z ⧸ (⨆ i, LinearMap.range (B i))),
      ∀ x : M,
        w (Submodule.mkQ (⨆ i, LinearMap.range (A i)) x) =
          Submodule.mkQ (⨆ i, LinearMap.range (B i)) (e x) := by
  exact fibre_induced_isomorphism e he (⨆ i, LinearMap.range (A i))
    (⨆ i, LinearMap.range (B i)) hk (fibre_difference_surjective e he A B h)

end BMSZ.Theory.LeviExtension.Effective
