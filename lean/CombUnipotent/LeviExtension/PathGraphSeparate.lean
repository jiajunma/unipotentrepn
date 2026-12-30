import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # Separated values imply injectivity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R B F J D : Type} [CommRing R] [CommRing B] [Field F]
    (v : B →+* (J → R)) (g : R →+* B) (z : B) (I : Ideal B)
    (χ : D → B →+* F) (τ : R →+* F)

/-- Separated values imply injectivity. -/
theorem path_graph_separate {A : Type} (b : A → B)
    (h : ∀ a a' : D, a ≠ a' → ∃ x : A, χ a (b x) ≠ χ a' (b x)) :
    Function.Injective χ := by
  intro a a' heq
  by_contra hne
  obtain ⟨x, hx⟩ := h a a' hne
  exact hx (congrArg (fun φ : B →+* F => φ (b x)) heq)

end BMSZ.Theory.LeviExtension.Effective
