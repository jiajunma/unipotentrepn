import CombUnipotent.Howe.CompactJetDirections
import CombUnipotent.Howe.SobolevStage
import CombUnipotent.Theory.SmoothGlobalization

/-!
# Compact smooth vectors of a unitary witness on an actual stage

The same form gives the compact topology and recovers every
Hilbert vector satisfying the strong compact equations.
-/

noncomputable section
namespace BMSZ.Howe.CompactJet
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.StarExact.Decay Theory.GoodSobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Theta Analysis.OpenCell.Closure Theory.GoodIntegral.Generation Theory.GoodOscillator
open Theory Analysis.SectionTen
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

variable {S : Stage} {X : Smooth S} {d : S.toClassicalGroup.CoverData}
  (a : CasselmanWallach d X.π) (b : Witness X)

include a

theorem stage_vectors : Vectors b := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  let A := (CartanAxes.exists_axes S.space S.sig).some
  refine ⟨_,compactLine d A,line_direction d A,fun z hz ↦ ?_⟩
  exact (vector_iff A a b.form.space b.form (z [])).mp ⟨z,hz,rfl⟩

theorem stage : Vectors b ∧ Bar.Sobolev b :=
  ⟨stage_vectors a b,Sobolev.stage_sobolev a b⟩

theorem stage_all (y : b.form.space.H) :
    StrongVector (b.form.bridge X.strong).act (allLines (S := S.toClassicalGroup)) y ↔
      y ∈ Set.range b.form.space.embed := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  exact all_iff a b.form.space b.form y

end BMSZ.Howe.CompactJet
