import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # Label equality implies character equality, and injectivity of χ gives injectivity of p -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J D : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : D → B →+* F) (τ : R →+* F)

/-- Label equality implies character equality, and injectivity of χ gives injectivity of p. -/
theorem path_graph_injective {R B F J D : Type} [CommRing R] [CommRing B] [Field F] (v : B →+* (J → R)) (χ : D → B →+* F) (τ : R →+* F) (hi : Function.Injective χ) (p : D → J) (hp : ∀ a y, χ a y = τ (v y (p a))) : Function.Injective p := by
  intro a b h
  apply hi
  apply RingHom.ext
  intro y
  rw [hp a y, hp b y, h]

end BMSZ.Theory.LeviExtension.Effective
