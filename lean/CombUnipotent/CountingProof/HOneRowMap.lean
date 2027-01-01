import CombUnipotent.CountingProof.HOneRowBound
import CombUnipotent.CountingProof.HOneRowLift
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The lifted span maps onto the entire product of integral spans. -/
theorem cosetRows_basal [Fintype C] [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) (I : Set H) : Submodule.map (cosetRows e).toLinearMap (Wall.basal (cosetBasis e d) (Prod.snd ⁻¹' I)) = Submodule.pi Set.univ (fun _ : C => Wall.basal d I) := by
  apply Submodule.ext
  intro w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact cosetRows_basal_mem e d I v hv
  · intro hw
    refine ⟨(cosetRows e).symm w, cosetRows_basal_inverse e d I w hw, ?_⟩
    exact (cosetRows e).apply_symm_apply w

end BMSZ.Counting.Hecke
