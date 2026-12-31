import CombUnipotent.LeviExtension.WindowWordMultiply
import CombUnipotent.LeviExtension.WindowWordInclusion
import CombUnipotent.LeviExtension.WindowAlgebraSpan

/-! # Ordered products span the algebra under covariance and generation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A K : Type} [Ring A] [Algebra ℂ A] [Group K]
    (U : Subalgebra ℂ A) (r : K →* A)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Ordered products span the algebra under covariance and generation. -/
theorem window_word_span
    (hc : ∀ k : K, ∀ u : U, r k * (u : A) * r k⁻¹ ∈ U)
    (hg : Algebra.adjoin ℂ ((U : Set A) ∪ Set.range r) = ⊤) :
    Submodule.span ℂ (Set.range (fun z : U × K ↦ (z.1 : A) * r z.2)) = ⊤ := by
  refine window_algebra_span
    (P := Set.range (fun z : U × K ↦ (z.1 : A) * r z.2))
    (S := (U : Set A) ∪ Set.range r)
    (hm := ?_) (h := ?_) (hs := ?_) (hg := hg)
  · intro a b ha hb
    exact window_word_multiply (U := U) (r := r) (hc := hc)
      (a := a) (b := b) (ha := ha) (hb := hb)
  · refine ⟨((1 : U), (1 : K)), ?_⟩
    simp
  · exact window_word_inclusion (U := U) (r := r)

end BMSZ.Theory.LeviExtension.CompactBase
