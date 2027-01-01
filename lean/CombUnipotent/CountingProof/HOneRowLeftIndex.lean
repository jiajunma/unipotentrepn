import CombUnipotent.CountingProof.HOneCosLeftPath
import CombUnipotent.CountingProof.HeckeCosetRows

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The left reachable set contains precisely the copies of the integral reachable set. -/
theorem ambient_left_principal_indices [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c : C) (i : H) : {z : C × H | Wall.reach (Wall.lhs (ambientAction φ)) (cosetBasis e d) (c,i) z} = Prod.snd ⁻¹' {j : H | Wall.reach (Wall.lhs (doubleAction H)) d i j} := by
  ext z
  rcases z with ⟨a, j⟩
  exact ambient_left_path_iff φ e he d c a i j

end BMSZ.Counting.Hecke
