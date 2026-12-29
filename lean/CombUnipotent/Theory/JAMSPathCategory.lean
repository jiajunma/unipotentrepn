import CombUnipotent.Theory.JAMSPathExistence

/-! # The continuous infinitesimal operator on the two smooth categories -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Theory.InducedUnitary
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open scoped ContDiff

theorem classical_path_operator {A : ClassicalGroup} {X : Action A.G} (h : SmoothModerate A
    (operators X)) (c : ℝ → A.G) (hc : OpenCell.Compact.Direction c) :
    ∃ D : X.V →L[ℂ] X.V, PathOperator X c D := by
  letI : PolynormableSpace ℂ X.V := h.poly
  letI : FirstCountableTopology X.V := h.count
  exact path_operator_exists (X := X) h.complete c (h.smooth c hc)

theorem typeA_path_operator {G : Type} [Group G] {X : Action G} [TopologicalSpace G] {n : ℕ} {m : G
    → Mat n} {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (h : TypeACW m X d) (c : ℝ → G) (hc :
    OpenCell.Compact.Direction c) :
    ∃ D : X.V →L[ℂ] X.V, PathOperator X c D := by
  letI := h.1
  letI := h.2.1
  exact path_operator_exists (X := X) h.2.2.1 c (h.2.2.2.2.1 c hc)

end BMSZ.Theory.Paper.JAMS.Family
