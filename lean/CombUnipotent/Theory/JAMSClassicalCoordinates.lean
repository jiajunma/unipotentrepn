import CombUnipotent.Theory.JAMSCharacter
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! # Antidiagonal coefficients and a regular diagonal element -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The rows in which the form is symmetric or alternating and nondegenerate. -/
def classicalSize (f : Family) (n : ℕ) : Prop :=
  f = .orthogonal ∨ (f = .symplectic ∧ Even n)

/-- The unique antidiagonal coefficient in a row of the defining form. -/
def gramSign (f : Family) (i : Fin n) : ℂ := f.gram n i i.rev

/-- Diagonal entries of a regular element, in the original order. -/
def separatingEntry (i : Fin n) : ℂ := (n : ℂ) - 1 - 2 * i.val

end BMSZ.Theory.Paper.JAMS.Family
