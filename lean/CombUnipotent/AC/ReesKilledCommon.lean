import CombUnipotent.AC.ReesOriginRelation
import CombUnipotent.AC.ReesIntersectionRelation
import CombUnipotent.AC.ReesAtZero
import CombUnipotent.AC.ReesCommon

/-! # The common origin and the intersection term carry the specialized action
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A R M : Type} [Ring A] [Ring R] [AddCommGroup M] [Module A M] (σ : A →+* R) (s t : End A M)

theorem killed_common (h : Commute s t)
    (hk : ∀ a : A, σ a = 0 → ∃ b c : A, ∀ x : M, a • x = b • s x + c • t x) :
    common s t (killed σ) := by
  constructor
  · exact layer_relation σ _ _ (fun a ha x _ ↦ origin_relation σ s t hk a ha x)
  · exact layer_relation σ _ _ (intersection_relation σ s t h hk)

theorem killed_parameters (h : Commute s t)
    (u v : A) (hu : ∀ x : M, s x = u • x) (hv : ∀ x : M, t x = v • x)
    (hk : ∀ a : A, σ a = 0 → ∃ b c : A, a = b * u + c * v) :
    common s t (killed σ) :=
  killed_common σ s t h (kernel_of_parameters σ s t u v hu hv hk)

end BMSZ.AC.Rees
