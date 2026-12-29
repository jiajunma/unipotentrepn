import CombUnipotent.Theory.JAMSDiagonalCartan
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Canonical column pairs of the reflected diagonal -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Finset

/-- Interior columns occur in opposite pairs. In type C the endpoint
contributes a further weight on the same diagonal coordinate. -/
def classicalColumns (f : Family) {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  if f = .symplectic ∧ i < i.rev then insert i.rev (Ioo i i.rev) else Ioo i i.rev

/-- Candidate column pairs for the classical positive system, in the
ordering of the given matrix flag. -/
def classicalSlots (f : Family) (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p ↦ p.2 ∈ classicalColumns f p.1

end BMSZ.Theory.Paper.JAMS.Family
