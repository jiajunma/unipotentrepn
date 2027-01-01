import CombUnipotent.CountingProof.HOneAmbMean
import CombUnipotent.CountingProof.HOneAmbIntegrand
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- The actual intertwiner dimension scales by the number of cosets. -/
theorem ambient_multiplicity [FiniteDimensional ℂ V] [Fintype C] [Fintype H] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (d : Basis H ℂ (H → ℂ)) (c : C) (i : H) (X : Representation ℂ H V) : ambientMultiplicity φ e d (c,i) X = Fintype.card C * cellMultiplicity d i X := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul, ambientMultiplicity_mean, cellMultiplicity_mean, ← mean_mul]
  exact congrArg mean (funext fun h => ambient_character_product φ e he d c i X h)

end BMSZ.Counting.Hecke
