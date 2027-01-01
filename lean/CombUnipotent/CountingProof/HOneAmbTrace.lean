import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- The trace on the right restriction sums all ambient diagonal entries. -/
theorem ambientRight_trace [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G)
    (d : Basis H ℂ (H → ℂ)) (o : C × H) (h : H) :
    (ambientRight φ e d o).character h =
      ∑ z : C × H, componentDiagonal (ambientAction φ) (cosetBasis e d) o (1,h) z := by
  change (componentAction (ambientAction φ) (cosetBasis e d) o).character (1, h) = _
  exact componentAction_character (ambientAction φ) (cosetBasis e d) o (1, h)

end BMSZ.Counting.Hecke
