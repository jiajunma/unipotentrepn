import CombUnipotent.Theory.GoodIntegralGeneratedCoordinates

/-! # The noncompact infinitesimal directions in the chosen group -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Generation
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module MeasureTheory QuotientDual
open scoped Classical
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open Analysis.Positive.ClassicalRoots.Native.Extension
open Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} (a : S.CoverData) {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)

def toTangent (S : ClassicalGroup) : real S.space →ₗ[ℝ] tangentSpace S :=
  (matrices S.space).toLinearMap.comp (real S.space).subtype |>.codRestrict _
    (fun x ↦ ⟨x.val,x.prop,rfl⟩)

def part (S : ClassicalGroup) : noncompact S.space →ₗ[ℝ] tangentSpace S :=
  (toTangent S).comp (Submodule.inclusion (fun _ h ↦ h.1))

def axis (i : Index S.space) : tangentSpace S := part S (noncompactVector i)

def derivative : Moment.Differential (S.native.paths a.finite) π where
  atLine i := (WeakAction.operator a w (axis i)).toLinearMap
  deriv i x L := by
    let d := (S.native.axes a.finite).axis i
    have hd : Direction ((S.native.paths a.finite).line i) := ⟨d.cont,d.zero,d.add⟩
    exact WeakAction.along_test a w x L hd (X := axis i)
      (S.native.paths_strict a.finite i).hasDerivAt

theorem part_basis (i : Index S.space) :
    part S (realBasis S.space i) = axis i := by
  rw [realBasis,Module.Basis.mk_apply]
  rfl

end BMSZ.Theory.GoodIntegral.Generation
