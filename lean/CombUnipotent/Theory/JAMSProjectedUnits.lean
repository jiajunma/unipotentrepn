import CombUnipotent.Theory.JAMSMatrixSkewEquivariance
import CombUnipotent.Theory.JAMSQuadratic
import Mathlib.Tactic.Linarith

/-! # Reflected units and the multiplicity of the antidiagonal root -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

/-- A matrix unit minus its transpose for the defining form. -/
def projectedUnit {f : Family} {n : ℕ} (hc : classicalSize f n) (i j : Fin n) : f.Lie n :=
  matrixSkew hc (Matrix.single i j 1)

/-- The sign of the symmetry of the nondegenerate defining form. -/
def formSymmetry (f : Family) : ℂ := if f = .orthogonal then 1 else -1

/-- The opposite bracket has a different multiplicity on the antidiagonal. -/
def oppositeFactor (f : Family) {n : ℕ} (i j : Fin n) : ℂ :=
  1 - (if j = i.rev then formSymmetry f else 0)

/-- Weight on the projected diagonal unit with index k. -/
def projectedWeight {n : ℕ} (k i j : Fin n) : ℂ :=
  slotProbe k i - slotProbe k j

/-- Increment on the difference of the two diagonal units. -/
def projectedIncrement {n : ℕ} (i j : Fin n) : ℂ :=
  projectedWeight i i j - projectedWeight j i j

end BMSZ.Theory.Paper.JAMS.Family
