import CombUnipotent.AC.ReesMembership
import CombUnipotent.AC.ReesComparison

/-! # The common quotient in the exact lattice calculation
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M] (f : End A M) (I : Submodule A M)

theorem layer_diamond :
    Nonempty (layer f.range (f.range ⊔ I) ≃ₗ[A] layer (f.range ⊓ I) I) := by
  let p : I →ₗ[A] (f.range ⊔ I : Submodule A M) := Submodule.inclusion le_sup_right
  refine same_layer p LinearMap.id ?_ ?_ ?_
  · intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨⟨b,hb⟩,by change a + b - b ∈ f.range; rwa [add_sub_cancel_right]⟩
  · intro z hz
    exact ⟨⟨z,hz⟩,by change z - z ∈ f.range ⊓ I; rw [sub_self]; exact Submodule.zero_mem _⟩
  · intro z
    exact ⟨fun h ↦ ⟨h,z.prop⟩,fun h ↦ h.1⟩

end BMSZ.AC.Rees
