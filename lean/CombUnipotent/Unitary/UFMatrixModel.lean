import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Kronecker ComplexConjugate InnerProductSpace

variable {K I J : Type} [Group K] [TopologicalSpace K]

/-- A finite continuous action in unitary coordinates. -/
def unitaryMatrixAction [Fintype I] [DecidableEq I] (T : K → Matrix I I ℂ) : Prop :=
  T 1 = 1 ∧ (∀ g h : K, T (g * h) = T g * T h) ∧
    (∀ k : K, T k⁻¹ = (T k)ᴴ) ∧ ∀ i j : I, Continuous (fun k => T k i j)

/-- A bilinear row and column evaluation. -/
def matrixTest [Fintype I] (a : I → ℂ) (M : Matrix I I ℂ) (v : I → ℂ) : ℂ :=
  ∑ i : I, a i * (∑ j : I, M i j * v j)

/-- A scalar function realized by a row, column and a finite unitary action. -/
def finiteUnitaryCoefficient (f : K → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (T : K → Matrix I I ℂ) (a v : I → ℂ),
    unitaryMatrixAction T ∧ ∀ k, matrixTest a (T k) v = f k

end BMSZ.Theory.Paper.JAMS
