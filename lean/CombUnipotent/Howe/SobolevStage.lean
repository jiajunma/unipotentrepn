import CombUnipotent.Howe.SobolevPair
import CombUnipotent.Howe.IntegralRowMetric
import CombUnipotent.Analysis.IntegralCycleFamilyDualSobolev

/-!
# The compact Sobolev statement on a stage of the induction

Keep the Hermitian form from the given witness. On a stage with
a Casselman–Wallach source its compact Sobolev assertion follows
directly from the comparison, without a globalization hypothesis.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Theory Theory.InducedUnitary Theory.WavefrontRow.Incidence
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.SectionTen Analysis.Positive Analysis.OpenCell.Closure
open Theory.GoodIntegral.Directional UnitaryLift

variable {S : Stage} {X : Smooth S} {d : S.toClassicalGroup.CoverData}
  (a : CasselmanWallach d X.π) (b : Witness X)

include a in
theorem stage_sobolev : Bar.Sobolev b := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  exact with_compact_words a b.form.space b.form

include a in
theorem stage_source :
    letI : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
    SmoothTopology (⇑X.π ∘ S.native.K.subtype) {p | Direction p} (normA (Bar.inclusion b)) :=
  Bar.source b (stage_sobolev a b)

variable {A : ClassicalGroup} {δ : A.CoverData} {Y V : Action A.G}
  {J : Pairing Y.V V.V} (r : Contragredient δ (operators Y) (operators V) J)
  (hg : Genuine A.native.defining (operators Y)) (hu : Unitarizable Y)

def HasSmoothPair (A : ClassicalGroup) (Y V : Action A.G) (J : Pairing Y.V V.V) : Prop :=
  letI : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : UniformSpace V.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  letI : IsUniformAddGroup V.V := isUniformAddGroup_of_addCommGroup
  Nonempty (SmoothPair A (operators Y) (operators V) J)

include r hg hu in
theorem action_pair : HasSmoothPair A Y V J := by
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace V.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup V.V := isUniformAddGroup_of_addCommGroup
  obtain ⟨K,v⟩ := (SmoothTower.form_iff Y).mp hu
  exact has_smoothPair r v hg

end BMSZ.Howe.Sobolev
