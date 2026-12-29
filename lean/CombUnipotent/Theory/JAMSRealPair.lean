import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Symmetric.MarkedComplexify

/-! # Real coordinates of complex matrix Lie actions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Coordinates determined by two real Lie algebra elements, with values
in a complex Lie algebra. The target can be infinite-dimensional. -/
def pairExpansion {R : Type} [LieRing R] {L : Type} [LieRing L] [LieAlgebra ℂ L]
    (i : R →+ L) (p : R × R) : L :=
  i p.1 + Complex.I • i p.2

/-- Transport the values of the real operators along the coordinate bijection. -/
def pairExtension {R : Type} [LieRing R] {L M : Type} [LieRing L] [LieAlgebra ℂ L]
    [LieRing M] [LieAlgebra ℂ M] (i : R →+ L) (d : R →+ M)
    (hi : Function.Bijective (pairExpansion i)) (z : L) : M :=
  pairExpansion d ((Equiv.ofBijective _ hi).symm z)

end BMSZ.Theory.Paper.JAMS.Family
