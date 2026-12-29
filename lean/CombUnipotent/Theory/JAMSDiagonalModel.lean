import CombUnipotent.Theory.JAMSGramProducts
import CombUnipotent.Theory.JAMSReflectedSigns
import Mathlib.Algebra.Lie.CartanSubalgebra

/-! # The diagonal subalgebra and a separating element -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The diagonal in the original matrix coordinates of the group. -/
def matrixDiagonal (f : Family) (n : ℕ) : LieSubalgebra ℂ (f.Lie n) where
  carrier := {x | x.val.IsDiag}
  zero_mem' := Matrix.isDiag_zero
  add_mem' := fun {a b} ha hb ↦ Matrix.IsDiag.add ha hb
  smul_mem' := fun c _ ha ↦ Matrix.IsDiag.smul c ha
  lie_mem' := by
    intro a b ha hb
    change (a.val * b.val - b.val * a.val).IsDiag
    rw [diagonal_matrices_commute ha hb, sub_self]
    exact Matrix.isDiag_zero

/-- One regular diagonal element, including the empty matrix. -/
def regularDiagonal (f : Family) (n : ℕ) : f.Lie n :=
  ⟨Matrix.diagonal separatingEntry, diagonal_skew_of_rev separating_rev⟩

end BMSZ.Theory.Paper.JAMS.Family
