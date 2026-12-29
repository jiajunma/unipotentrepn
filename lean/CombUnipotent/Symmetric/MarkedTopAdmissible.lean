import CombUnipotent.Symmetric.MarkedTopComparison
import CombUnipotent.Symmetric.MarkedSimpleClassification

/-! # The comparison on simple admissible Fréchet actions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Analysis BMSZ.Analysis.QuotientDual MeasureTheory

variable {G K : Type} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  (i : K →* G)

/-- Strong continuity and the Fréchet space conditions on the original action. -/
structure StrongFrechet (X : Action G) : Prop where
  polynorm : PolynormableSpace ℂ X.V
  first : FirstCountableTopology X.V
  complete : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _)
  strong (v : X.V) : Continuous fun g ↦ X.act g v

def admissibleActions : Set (Action G) :=
  {X | StrongFrechet X ∧ IrreducibleMultiplicity i (operators X)}

theorem line_mem_admissible (χ : G →* ℂ) (hc : Continuous χ) :
    lineAction χ ∈ admissibleActions i := by
  obtain ⟨_, hs, hm, hp, hf, hd⟩ := simple_line_of_continuous i χ hc
  exact ⟨⟨hp, hf, hd, hs⟩, hm⟩

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  [SecondCountableTopology K] [IsMulCommutative G] [ContinuousInv G] (hi : Continuous i)

include dk hi in
theorem admissibleClassConditions : ClassConditions (admissibleActions i) where
  finite X := by
    have h : StrongFrechet X.val := X.property.1.1
    letI := h.polynorm
    letI := h.first
    exact finite_cartan i X.val dk hi h.complete h.strong X.property.1.2 X.property.2
  strong X := X.property.1.1.strong
  lines := line_mem_admissible i

def admissibleClassEquiv (hi : Continuous i) :
    simpleClasses (admissibleActions i) ≃ ContinuousClasses G :=
  continuousClassEquiv (admissibleClassConditions i dk hi)

include dk hi in
theorem admissibleClassEquiv_action (X : SimpleObject (admissibleActions i)) (g : G)
    (v : X.val.V) :
    X.val.act g v =
      characterEquiv G (admissibleClassEquiv i dk hi (topClass X)).val g • v :=
  continuousClassEquiv_action (admissibleClassConditions i dk hi) X g v

include dk hi in
theorem admissible_nonzero_iff (X Y : SimpleObject (admissibleActions i)) :
    (∃ f : X.val.V →L[ℂ] Y.val.V, X.val.Intertwines Y.val f ∧ f ≠ 0) ↔
      topClass X = topClass Y := by
  letI := (admissibleClassConditions i dk hi).finite X
  letI := (admissibleClassConditions i dk hi).finite Y
  exact nonzero_intertwiner_iff X Y

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
