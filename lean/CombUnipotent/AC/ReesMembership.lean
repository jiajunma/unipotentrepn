import CombUnipotent.AC.ReesChains

/-! # Membership in the saturation of a stable submodule
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) (I : Submodule R M)

theorem saturation_mem (h : ∀ x ∈ I, f x ∈ I) (x : M) :
  x ∈ saturation f I ↔ ∃ n : ℕ, (f ^ n) x ∈ I := by
  exact Submodule.mem_iSup_of_directed _ (preimages_mono f I h).directed_le

end BMSZ.AC.Rees
