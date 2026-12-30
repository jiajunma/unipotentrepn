import CombUnipotent.LeviExtension.FibreDifferenceMap

/-! # Intertwining carries the sum of operator images onto the corresponding sum -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- Intertwining carries the sum of operator images onto the corresponding sum. -/
theorem fibre_difference_surjective
    (e : M →ₗ[Ω] Z) (he : Function.Surjective e)
    (A : I → End Ω M) (B : I → End Ω Z)
    (h : ∀ i x, e (A i x) = B i (e x)) :
    Submodule.map e (⨆ i, LinearMap.range (A i)) =
      ⨆ i, LinearMap.range (B i) := by
  rw [Submodule.map_iSup]
  apply congrArg iSup
  funext i
  exact fibre_difference_map e he (A i) (B i) (h i)

end BMSZ.Theory.LeviExtension.Effective
