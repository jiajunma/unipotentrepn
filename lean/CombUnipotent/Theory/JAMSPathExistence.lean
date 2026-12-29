import CombUnipotent.Theory.JAMSPathOperator

/-! # Existence and uniqueness of the operator for each weakly smooth path -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Theory.InducedUnitary
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open scoped ContDiff

theorem path_operator_exists {G : Type} [Group G] {X : Action G} [PolynormableSpace ℂ X.V]
    [FirstCountableTopology X.V] (hcomp : @CompleteSpace X.V
    (IsTopologicalAddGroup.rightUniformSpace _)) (c : ℝ → G) (hs : ∀ v : X.V, ∀ L : X.V →L[ℂ] ℂ,
    ContDiff ℝ ∞ (fun t ↦ L (X.act (c t) v))) :
    ∃ D : X.V →L[ℂ] X.V, PathOperator X c D := by
  letI : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  letI : CompleteSpace X.V := hcomp
  let T : ℝ → X.V →L[ℂ] X.V := fun t ↦ operators X (c t)
  have hT : OpenCell.Closure.Smooth T := hs
  obtain ⟨R, _, hr⟩ := OpenCell.Closure.Smooth.differential hT
  refine ⟨R 0, ?_⟩
  intro v L
  exact hr 0 v L

end BMSZ.Theory.Paper.JAMS.Family
