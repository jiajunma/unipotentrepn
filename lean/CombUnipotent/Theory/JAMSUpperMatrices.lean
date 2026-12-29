import CombUnipotent.Theory.JAMSDiagonalCartan
import Mathlib.LinearAlgebra.Matrix.Block

/-! # The triangular filtration in the defining columns -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The actual upper triangular subalgebra in the defining representation. -/
def matrixUpper (f : Family) (n : ℕ) : LieSubalgebra ℂ (f.Lie n) where
  carrier := {x | x.val.IsUpperTriangular}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun {a b} ha hb ↦ Matrix.BlockTriangular.add ha hb
  smul_mem' := fun c _ ha ↦ Matrix.BlockTriangular.smul ha c
  lie_mem' := by
    intro x y hx hy
    change x.val.BlockTriangular id at hx
    change y.val.BlockTriangular id at hy
    change (x.val * y.val - y.val * x.val).BlockTriangular id
    exact (hx.mul hy).sub (hy.mul hx)

/-- The strict lower part in the same ordering of the columns. -/
def strictLower {n : ℕ} (A : Mat n) : Mat n :=
  Matrix.of fun i j ↦ if j < i then A i j else 0

end BMSZ.Theory.Paper.JAMS.Family
