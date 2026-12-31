import CombUnipotent.LeviExtension.WindowNaturalEntry
import CombUnipotent.LeviExtension.VectorMean

/-! # The required function is a continuous-translate mean belonging to W -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (R : Dual ℂ (K → ℂ))
    [TopologicalSpace K] (W : Submodule ℂ (K → ℂ)) (P : End ℂ V)

/-- The required function is a continuous-translate mean belonging to W. -/
theorem window_natural_image (hP : ∀ (x : V) (l : Dual ℂ V), l (P x) = R (fun k ↦ l (r k x))) (hW : ∀ f : K → ℂ, Continuous f → (fun g ↦ R (fun t ↦ f (g * t))) ∈ W) (hc : ∀ x : V, ∀ l : Dual ℂ V, Continuous (fun k ↦ l (r k x))) : ∀ x : V, ∀ l : Dual ℂ V, (fun k ↦ l (r k (P x))) ∈ W := by
  intro x l
  have hmem : (fun g ↦ R (fun t ↦ l (r (g * t) x))) ∈ W :=
    hW (fun k ↦ l (r k x)) (hc x l)
  have heq : (fun g ↦ R (fun t ↦ l (r (g * t) x))) =
      (fun k ↦ l (r k (P x))) := by
    funext g
    exact (window_natural_entry r R P hP x l g).symm
  rw [← heq]
  exact hmem

end BMSZ.Theory.LeviExtension.CompactBase
