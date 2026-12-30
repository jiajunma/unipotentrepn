import CombUnipotent.LeviExtension.PathGraphInjective
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # Turn the label map into an equivalence preserving the character formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J D : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : D → B →+* F) (τ : R →+* F)

/-- Turn the label map into an equivalence preserving the character formula. -/
theorem path_graph_equiv {R B F J D : Type} [CommRing R] [CommRing B] [Field F] (v : B →+* (J → R)) (χ : D → B →+* F) (τ : R →+* F) [Fintype D] [Fintype J] (hi : Function.Injective χ) (hcard : Fintype.card D = Fintype.card J) (p : D → J) (hp : ∀ a y, χ a y = τ (v y (p a))) : ∃ e : D ≃ J, ∀ a y, χ a y = τ (v y (e a)) := by
  have hpi : Function.Injective p := path_graph_injective v χ τ hi p hp
  have hbij : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr ⟨hpi, hcard⟩
  refine ⟨Equiv.ofBijective p hbij, ?_⟩
  intro a y
  change χ a y = τ (v y (p a))
  exact hp a y

end BMSZ.Theory.LeviExtension.Effective
