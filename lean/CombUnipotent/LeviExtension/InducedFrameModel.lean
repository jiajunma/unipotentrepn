import CombUnipotent.LeviExtension.InducedTraceFormula
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- Real coordinate in a matrix frame with the positive trace pairing. -/
def realFrameEntry (N X : Matrix κ κ ℂ) : ℝ :=
  (Matrix.trace (Nᴴ * X)).re

/-- Real matrix of the two-sided curve in the specified frame. -/
def adjointFrameCurve (N : ι → Matrix κ κ ℂ) (F J : ℝ → Matrix κ κ ℂ)
    (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => realFrameEntry (N i) (F t * N j * J t)

/-- Real matrix of the commutator with the tangent. -/
def adjointFrameTangent (N : ι → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => realFrameEntry (N i) (U * N j - N j * U)

/-- The sum of the commutators with the conjugate transposes. -/
def adjointTraceMatrix [Fintype ι] (N : ι → Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  ∑ i : ι, (N i * (N i)ᴴ - (N i)ᴴ * N i)

end BMSZ.Theory.LeviExtension
