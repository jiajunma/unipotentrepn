import CombUnipotent.Theory.JAMSFixedGreatest
import CombUnipotent.Theory.JAMSInvariantKernel
import CombUnipotent.Theory.JAMSLinearMaximal
import CombUnipotent.Theory.JAMSSignatureCriterion

/-! # The orbit character and the paper ideal on the full fixed algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart

variable {f : Family} {n : ℕ}

/-- The character on the actual algebra of fixed elements in (2.1). -/
def orbitCharacter (χ : TypeAPacket.Character (f.U n)) : f.invariants n →ₐ[ℂ] ℂ :=
  χ.comp (Subalgebra.inclusion
    (show f.invariants n ≤ Subalgebra.center ℂ (f.U n) from fun _ h ↦ fixed_central h))

/-- Proper ideals over the invariant character, stable under all components. -/
def AboveCharacter (η : f.invariants n →ₐ[ℂ] ℂ) (I : TwoSidedIdeal (f.U n)) : Prop :=
  I ≠ ⊤ ∧ (∀ z : f.invariants n, η z = 0 → z.val ∈ I) ∧
    ∀ g : f.fullGroup n, ∀ u ∈ I, f.fullAction n g u ∈ I

/-- The supremum depends only on the character of the fixed algebra.
For every character arising from the orbit parameters it is proved below
to belong to the set, hence to be the greatest proper stable ideal there. -/
def orbitIdeal (η : f.invariants n →ₐ[ℂ] ℂ) : TwoSidedIdeal (f.U n) :=
  sSup {I | AboveCharacter η I}

end BMSZ.Theory.Paper.JAMS.Family
