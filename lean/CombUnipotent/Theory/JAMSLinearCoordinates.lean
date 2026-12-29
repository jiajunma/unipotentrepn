import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Symmetric.MarkedBorelProjection
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The coordinate endomorphism and triangular convention in the four type A rows -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

/-- Send a linear-family Lie generator to the endomorphism whose matrix in
the chosen basis is the given one. The column convention fixes the Borel. -/
def asEnd {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : Basis (Fin n) ℂ V) : Family.linear.Lie n →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (Matrix.toLinAlgEquiv B).toLieEquiv.toLieHom.comp
    (skewAdjointMatricesLieSubalgebra (Family.linear.gram n)).incl

/-- The coordinates on the diagonal used in the shift by rho. -/
def listEntry (l : List ℤ) {n : ℕ} (i : Fin n) : ℤ :=
  l.getD i.val 0

end BMSZ.Theory.Paper.JAMS.Family
