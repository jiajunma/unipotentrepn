import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Row vanishing on group translates implies vanishing on all algebra translates. -/
theorem rank_column_vanishing (P : Representation ℂ G V) (w : V) (ℓ : V →ₗ[ℂ] ℂ) (h : ∀ g, ℓ (P g w) = 0) (a : MonoidAlgebra ℂ G) : ℓ (P.asAlgebraHom a w) = 0 := by
  refine MonoidAlgebra.induction_on
    (motive := fun t : MonoidAlgebra ℂ G => ℓ (P.asAlgebraHom t w) = 0) a ?_ ?_ ?_
  · intro g
    change ℓ (P.asAlgebraHom (MonoidAlgebra.single g (1 : ℂ)) w) = 0
    rw [Representation.asAlgebraHom_single_one]
    exact h g
  · intro u v hu hv
    rw [map_add]
    rw [LinearMap.add_apply]
    rw [map_add]
    rw [hu, hv, add_zero]
  · intro r u hu
    rw [map_smul]
    rw [LinearMap.smul_apply]
    rw [map_smul]
    rw [hu, smul_zero]

end BMSZ.Counting.JInduction
