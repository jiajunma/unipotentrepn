import CombUnipotent.Theory.JAMSAutomorphisms
import CombUnipotent.Theory.CentralDuflo
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! # Stability and the restricted central kernel -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {f : Family} {n : ℕ}

/-- The elements of the original ideal whose entire orbit stays in the ideal. -/
def stablePart (I : TwoSidedIdeal (f.U n)) : TwoSidedIdeal (f.U n) :=
  ⨅ g : f.fullGroup n, I.comap (f.fullAction n g)

/-- Restrict the kernel of a full central character to the fixed algebra. -/
def fixedKernel (χ : TypeAPacket.Character (f.U n)) : Set (f.U n) :=
  {x | ∃ z : Subalgebra.center ℂ (f.U n), z.val = x ∧ z.val ∈ f.invariants n ∧ χ z = 0}

/-- The proper stable ideals over the restricted central character. -/
def OverFixed (χ : TypeAPacket.Character (f.U n)) (I : TwoSidedIdeal (f.U n)) : Prop :=
  I ≠ ⊤ ∧ fixedKernel χ ⊆ I ∧
    ∀ g : f.fullGroup n, ∀ u ∈ I, f.fullAction n g u ∈ I

end BMSZ.Theory.Paper.JAMS.Family
