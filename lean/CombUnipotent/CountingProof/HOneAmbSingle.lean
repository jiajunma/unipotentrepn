import CombUnipotent.CountingProof.HOneAmbDiagonal
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- Each coset contributes the full integral trace. -/
theorem ambient_copy_trace [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c : C) (i : H) (a : C) (h : H) :
    (∑ j : H, componentDiagonal (ambientAction φ) (cosetBasis e d) (c,i) (1,h) (a,j)) = (rightCell d i).character h := by
  rw [rightCell_character d i h]
  exact Finset.sum_congr rfl fun j _ => ambient_diagonal φ e he d c i a h j

end BMSZ.Counting.Hecke
