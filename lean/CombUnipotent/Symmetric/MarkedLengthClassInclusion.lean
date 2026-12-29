import CombUnipotent.Symmetric.MarkedLengthClassMaps
import CombUnipotent.Symmetric.MarkedLengthClassTransport

/-! # Finite length on the compact finite vectors and admissibility -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual BMSZ.Analysis.SectionTen
open MeasureTheory

variable {G K : Type} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  (i : K →* G) {V I : Type} [AddCommGroup V] [Module ℂ V]
  (P : Moment.Paths V G I)

/-- A weak differential is required, but the quotient only remembers the action. -/
def lengthActions : Set (Action G) :=
  {X | StrongFrechet X ∧ ∃ D : Moment.Differential P (operators X),
    HarishChandra.FiniteLength (π := operators X) i D}

theorem line_mem_length (hp : OneParameterPaths P) (χ : G →* ℂ) (hc : Continuous χ) :
    lineAction χ ∈ lengthActions i P :=
  line_has_length i P hp χ hc

variable [Finite I]

theorem length_subset_admissible : lengthActions i P ⊆ admissibleActions i := by
  rintro X ⟨hx, D, hl⟩
  exact admissible_of_length i X hx P D hl

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  [SecondCountableTopology K] [IsMulCommutative G] [ContinuousInv G]

include dk in
theorem lengthClassConditions (hi : Continuous i) (hp : OneParameterPaths P) :
    ClassConditions (lengthActions i P) :=
  subclass_conditions (length_subset_admissible i P)
    (admissibleClassConditions i dk hi) (line_mem_length i P hp)

/-- Compare the two quotients through their common continuous algebraic class. -/
def lengthClassEquiv (hi : Continuous i) (hp : OneParameterPaths P) :
    simpleClasses (lengthActions i P) ≃ simpleClasses (admissibleActions i) :=
  compareClasses (lengthClassConditions i P dk hi hp) (admissibleClassConditions i dk hi)

include dk in
theorem lengthClassEquiv_apply (hi : Continuous i) (hp : OneParameterPaths P)
    (p : simpleClasses (lengthActions i P)) :
    lengthClassEquiv i P dk hi hp p = includeClasses (length_subset_admissible i P) p :=
  comparison_is_inclusion (lengthClassConditions i P dk hi hp)
    (admissibleClassConditions i dk hi) (length_subset_admissible i P) p

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
