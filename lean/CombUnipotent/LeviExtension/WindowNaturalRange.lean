import CombUnipotent.LeviExtension.WindowNaturalImage
import CombUnipotent.LeviExtension.WindowNaturalFixed
import CombUnipotent.LeviExtension.VectorMean

/-! # Coefficient membership characterizes membership in the range of P -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (R : Dual ℂ (K → ℂ))
    [TopologicalSpace K] (W : Submodule ℂ (K → ℂ)) (P : End ℂ V)

/-- Coefficient membership characterizes membership in the range of P. -/
theorem window_natural_range
    (hP : ∀ (x : V) (l : Dual ℂ V), l (P x) = R (fun k ↦ l (r k x)))
    (hr : ∀ f ∈ W, R f = f 1)
    (hW : ∀ f : K → ℂ, Continuous f → (fun g ↦ R (fun t ↦ f (g * t))) ∈ W)
    (hc : ∀ x : V, ∀ l : Dual ℂ V, Continuous (fun k ↦ l (r k x))) :
    ∀ y : V, y ∈ LinearMap.range P ↔ ∀ l : Dual ℂ V, (fun k ↦ l (r k y)) ∈ W := by
  intro y
  constructor
  · rintro ⟨x, hx⟩
    subst y
    exact window_natural_image (r := r) (R := R) (W := W) (P := P) hP hW hc x
  · intro hy
    exact ⟨y, window_natural_fixed (r := r) (R := R) (W := W) (P := P) hP hr y hy⟩

end BMSZ.Theory.LeviExtension.CompactBase
