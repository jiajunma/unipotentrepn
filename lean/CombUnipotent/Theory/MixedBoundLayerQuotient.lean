import CombUnipotent.Theory.MixedBoundSupportOpen

/-! # Subquotients of the given smooth action -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open Analysis.StarExact MeasureTheory
open _root_.ILS Orbit.MYD

variable {S : Stage} (X : Smooth S) (M N : Invariant X.π)


def quotient : Smooth S := by
  have := over_closed M N
  have := polynormable_quotient (over M N)
  have : FirstCountableTopology M.val :=
    TopologicalSpace.firstCountableTopology_induced _ X.E Subtype.val
  have := first_quotient (over M N)
  refine ⟨InductionStep.Layer M N,onLayer M N,?_,
    InductionStep.action X.compat.derived.stable M N,
    X.compat.subquotient X.compat.derived.stable M N⟩
  intro z
  obtain ⟨y,rfl⟩ := (over M N).mkQ_surjective z
  exact (over M N).continuous_mkQ.comp ((X.strong y.val).subtype_mk
    (fun g ↦ M.prop.2 _ _ y.prop))

theorem quotient_complete
    (hc : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _)) :
    @CompleteSpace (quotient X M N).E (IsTopologicalAddGroup.rightUniformSpace _) := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace M.val := M.prop.1.isComplete.completeSpace_coe
  have : FirstCountableTopology M.val :=
    TopologicalSpace.firstCountableTopology_induced _ X.E Subtype.val
  have : IsUniformAddGroup M.val := .comap M.val.toAddSubgroup.subtype
  have := over_closed M N
  exact QuotientAddGroup.completeSpace_right M.val (over M N).toAddSubgroup

theorem quotient_genuine (hg : Genuine S.native.defining X.π) :
    Genuine S.native.defining (quotient X M N).π := by
  intro hs g he hn z
  obtain ⟨y,rfl⟩ := (over M N).mkQ_surjective z
  have hy : restricted X.π M.val M.prop.2 g y = -y :=
    Subtype.ext (hg hs g he hn y.val)
  exact (congrArg (over M N).mkQ hy).trans (map_neg _ _)

end BMSZ.Theory.MixedBound
