import CombUnipotent.CountingProof.HOneAmbMultiplicity
import CombUnipotent.CountingProof.HOneAmbCard
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- All copies have exactly the integral occurrences. -/
theorem ambient_occurs_iff [FiniteDimensional ℂ V] [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c : C) (i : H) (X : Representation ℂ H V) : ambientMultiplicity φ e d (c,i) X ≠ 0 ↔ cellMultiplicity d i X ≠ 0 := by
  rw [ambient_multiplicity φ e he d c i X]
  have hc : Fintype.card C ≠ 0 := Nat.ne_of_gt (ambient_card_pos e)
  simp [hc]

end BMSZ.Counting.Hecke
