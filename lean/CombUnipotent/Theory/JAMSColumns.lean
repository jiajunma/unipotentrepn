import CombUnipotent.Theory.JAMSPacket
import Mathlib.Analysis.Matrix.Normed

/-! # The two matrix inclusions on their full real algebras -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator

variable {n : ℕ}

/-- Extension of the real matrix model to all matrices, including singular ones. -/
def realColumns (x : Matrix (Fin n) (Fin n) ℝ) : Mat n :=
  Matrix.of fun i j ↦ (x i j : ℂ)

/-- Pairs of blocks in the chosen quaternionic model on complex columns. -/
def quaternionBlocks (a b : Mat n) : Mat (n+n) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks a (-b) (b.map conj) (a.map conj))

/-- The underlying real-linear matrix map of the quaternionic model. -/
def quaternionColumns (x : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : Mat (n+n) :=
  quaternionBlocks (Matrix.of fun i j ↦ ⟨(x i j).re, (x i j).imI⟩)
    (Matrix.of fun i j ↦ ⟨(x i j).imJ, (x i j).imK⟩)

end BMSZ.Theory.Paper.JAMS.Family
