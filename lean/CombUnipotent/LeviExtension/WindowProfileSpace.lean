import CombUnipotent.LeviExtension.WindowProfileLinear
import CombUnipotent.LeviExtension.WindowProfileFinite
import CombUnipotent.LeviExtension.WindowProfileLeft
import CombUnipotent.LeviExtension.VectorMean

/-! # The coefficient range gives the desired window space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (x : V)

/-- The coefficient range gives the desired window space. -/
theorem window_profile_space [TopologicalSpace K]
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K ↦ r k x)))
    (hc : ∀ l : Dual ℂ V, Continuous (fun k ↦ l (r k x))) :
    ∃ W : Submodule ℂ (K → ℂ), FiniteDimensional ℂ W ∧
      (∀ h : K, ∀ f ∈ W, (fun g ↦ f (h * g)) ∈ W) ∧
      (∀ f ∈ W, Continuous f) ∧
      (∀ l : Dual ℂ V, (fun k ↦ l (r k x)) ∈ W) := by
  obtain ⟨L, hL⟩ := window_profile_linear (r := r) (x := x)
  refine ⟨LinearMap.range L, ?_, ?_, ?_, ?_⟩
  · exact window_profile_finite (r := r) (x := x) hf L hL
  · exact window_profile_left (r := r) (x := x) L hL
  · intro f hfW
    obtain ⟨l, hl⟩ := hfW
    have hfun : L l = (fun k ↦ l (r k x)) := by
      funext k
      exact hL l k
    rw [← hl, hfun]
    exact hc l
  · intro l
    refine ⟨l, ?_⟩
    funext k
    exact hL l k

end BMSZ.Theory.LeviExtension.CompactBase
