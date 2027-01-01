import CombUnipotent.CountingProof.HOneAmbOccurrence
import CombUnipotent.CountingProof.HOneAmbBoth
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- Projection takes ambient witnesses to integral witnesses. -/
theorem ambient_order_project [FiniteDimensional ℂ V] [FiniteDimensional ℂ Z] [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (X : Representation ℂ H V) (Y : Representation ℂ H Z) (h : ambientOrder φ e d X Y) : ConstituentOrder d X Y := by
  rcases h with ⟨⟨c, i⟩, ⟨a, j⟩, hX, hY, hBoth⟩
  exact ⟨i, j, (ambient_occurs_iff φ e he d c i X).mp hX,
    (ambient_occurs_iff φ e he d a j Y).mp hY,
    (ambient_both_iff φ e he d c a i j).mp hBoth⟩

end BMSZ.Counting.Hecke
