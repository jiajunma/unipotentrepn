import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Fock.OppositionPhase
import Mathlib.Analysis.Matrix.Normed

/-! # Infinitesimal equations in the two unitary rows -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition

variable {g : GroupLabel}

/-- The adjoint for the signature form, in the original block ordering. -/
def formAdjoint (g : GroupLabel) (A : Sq g) : Sq g :=
  metric g * Aᴴ * metric g

/-- The infinitesimal form equation before reindexing the complex columns. -/
def formSkew (g : GroupLabel) (A : Sq g) : Prop :=
  metric g * A = (-Aᴴ) * metric g

/-- The derivative of the phase along the lift starting at the identity. -/
def phaseSlope (g : GroupLabel) (A : Sq g) : ℂ :=
  if g.1 then A.trace / 2 else 0

end BMSZ.Theory.Paper.JAMS.Family
