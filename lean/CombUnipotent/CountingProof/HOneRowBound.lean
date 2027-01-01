import CombUnipotent.CountingProof.HOneRowRead
import CombUnipotent.CountingProof.HOneRowForward
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The image lies in the product submodule. -/
theorem cosetRows_basal_mem [Fintype C] [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) (I : Set H) (v : G → ℂ) (hv : v ∈ Wall.basal (cosetBasis e d) (Prod.snd ⁻¹' I)) : cosetRows e v ∈ Submodule.pi Set.univ (fun _ : C => Wall.basal d I) := by
  rw [Submodule.mem_pi]
  intro a ha
  rw [cosetRows_apply]
  exact coset_basal_slice e d I v hv a

end BMSZ.Counting.Hecke
