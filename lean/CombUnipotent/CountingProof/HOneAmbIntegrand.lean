import CombUnipotent.CountingProof.HOneAmbCharacter
import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- Extract the copy factor from the product of characters. -/
theorem ambient_character_product [FiniteDimensional ℂ V] [Fintype C] [Fintype H]
    (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x)
    (d : Basis H ℂ (H → ℂ)) (c : C) (i : H) (X : Representation ℂ H V) (h : H) :
    (ambientRight φ e d (c,i)).character h * X.character h⁻¹ =
      (Fintype.card C : ℂ) * ((rightCell d i).character h * X.character h⁻¹) := by
  rw [ambientRight_character φ e he d c i h, mul_assoc]

end BMSZ.Counting.Hecke
