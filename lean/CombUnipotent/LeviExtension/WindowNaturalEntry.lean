import CombUnipotent.LeviExtension.VectorMean

/-! # Specialize the projection identity to the translated linear form -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (R : Dual ℂ (K → ℂ))

/-- Specialize the projection identity to the translated linear form. -/
theorem window_natural_entry (P : End ℂ V)
    (hP : ∀ (x : V) (l : Dual ℂ V), l (P x) = R (fun k ↦ l (r k x)))
    (x : V) (l : Dual ℂ V) (g : K) :
    l (r g (P x)) = R (fun k ↦ l (r (g * k) x)) := by
  have h := hP x (l.comp (r g))
  have h' : l (r g (P x)) = R (fun k ↦ l (r g (r k x))) := by
    simpa only [LinearMap.comp_apply] using h
  have hfun : (fun k ↦ l (r g (r k x))) = (fun k ↦ l (r (g * k) x)) := by
    funext k
    rw [map_mul r g k, Module.End.mul_apply]
  rw [h', hfun]

end BMSZ.Theory.LeviExtension.CompactBase
