import CombUnipotent.LeviExtension.VectorMean

/-! # Evaluation at the identity forces equality against every linear form -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (R : Dual ℂ (K → ℂ))
    [TopologicalSpace K] (W : Submodule ℂ (K → ℂ)) (P : End ℂ V)

/-- Evaluation at the identity forces equality against every linear form. -/
theorem window_natural_fixed (hP : ∀ (x : V) (l : Dual ℂ V), l (P x) = R (fun k ↦ l (r k x))) (hr : ∀ f ∈ W, R f = f 1) (x : V) (hx : ∀ l : Dual ℂ V, (fun k ↦ l (r k x)) ∈ W) : P x = x := by
  apply Module.eval_apply_injective ℂ
  apply LinearMap.ext
  intro l
  calc
    l (P x) = R (fun k ↦ l (r k x)) := hP x l
    _ = (fun k ↦ l (r k x)) 1 := hr _ (hx l)
    _ = l x := by simp

end BMSZ.Theory.LeviExtension.CompactBase
