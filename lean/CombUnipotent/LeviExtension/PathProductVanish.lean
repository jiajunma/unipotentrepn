import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # The vanishing diagonal coordinate annihilates the product in each coordinate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : B →+* F) (τ : R →+* F)

/-- The vanishing diagonal coordinate annihilates the product in each coordinate. -/
theorem path_product_vanish [Fintype J] (a : J → B) (ha : ∀ i, v (a i) i = 0) : v (∏ i, a i) = 0 := by
  funext i
  simp only [map_prod, Finset.prod_apply, Pi.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ha i)

end BMSZ.Theory.LeviExtension.Effective
