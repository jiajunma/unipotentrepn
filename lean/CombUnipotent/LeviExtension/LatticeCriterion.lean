import CombUnipotent.LeviExtension.LatticeLength
import CombUnipotent.Howe.AlgebraicCriterion

/-! # Finite generation and length at a possibly singular inducing parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

open BMSZ.Analysis.SectionTen.HarishChandra

variable [FiniteDimensional ℂ V] (L : ParameterLattice M) (hs : ClassicalCover s)
  (h : L.Pieces) (ha : WellFounded ((· > ·) : L.auxiliary.Parts → _ → Prop))
  (hf : FiniteTypes L.auxiliary.K)

include hs h ha hf

/-- Uniform denominator on the whole family, from separate bounds
on finite collections of compact types. -/
theorem uniform_power : ∃ n : ℕ, ∀ x, (L.z ^ n) x ∈ L.A :=
  L.bounded_of_length h (L.auxiliary.finiteLength_of_acc hs ha hf)

/-- Once the auxiliary lattice passes the algebraic criterion, the
actual specialization has finite length and a finite generating
compact space. No finite generation of the ambient family is required. -/
theorem induced_finite :
    L.fibre.FiniteLength ∧
    ∃ U : Submodule ℂ (X ⧸ L.z.range), L.fibre.Stable U ∧ FiniteDimensional ℂ U ∧
      ∀ x, ∃ n, x ∈ L.fibre.stage U n := by
  have hl := L.length_of_pieces h (L.auxiliary.finiteLength_of_acc hs ha hf)
  exact ⟨hl,L.fibre.generators hl⟩

end BMSZ.Theory.LeviExtension
