import CombUnipotent.Theory.JAMSCharacter

/-! # Change of Lie model on the universal enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Extend a change of Lie model on all generators. -/
def extendLie {L M : Type} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    (e : L ≃ₗ⁅ℂ⁆ M) : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ M :=
  UniversalEnvelopingAlgebra.lift ℂ ((ι ℂ).comp e.toLieHom)

end BMSZ.Theory.Paper.JAMS.Family
