import CombUnipotent.Theory.JAMSLinearModel
import CombUnipotent.Theory.JAMSLinearRho

/-! # The two sets of relations before taking the left ideal -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The unshifted parameter in the standard chamber.  The Verma construction
performs the subtraction of rho exactly once. -/
def flagWeight (B : Basis (Fin n) ℂ V) (l : List ℤ) :
    (flag B (Equiv.refl _)).Weight :=
  halfWeight B (Equiv.refl _) (listEntry l)

/-- Evaluate the defining relation at an element of the standard Borel. -/
def flagGenerator (B : Basis (Fin n) ℂ V) (l : List ℤ)
    (y : triangular B (Equiv.refl _)) : (endData V).U :=
  (endData V).gen y.val - algebraMap ℂ (endData V).U
    ((flagWeight B l - (roots B (Equiv.refl _)).rho) (projection B (Equiv.refl _) y))

/-- The source generators of the left ideal in the matrix definition. -/
def matrixRelations (n : ℕ) (l : List ℤ) : Set (Family.linear.U n) :=
  {a | ∃ x : Family.linear.Lie n, (∀ i j, j < i → x.val i j = 0) ∧
    a = ι ℂ x - algebraMap ℂ (Family.linear.U n) (Family.weight l x)}

end BMSZ.Theory.Paper.JAMS.Family
