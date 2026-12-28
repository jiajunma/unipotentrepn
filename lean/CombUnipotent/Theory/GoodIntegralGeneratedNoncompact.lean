import CombUnipotent.Theory.GoodIntegralGeneratedAxes

/-! # Every real noncompact infinitesimal operator raises the degree by one -/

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

theorem noncompact_operator (Y : noncompact S.space)
    {R : Submodule ℂ E} {x : E} (hx : x ∈ R) :
    WeakAction.operator a w (part S Y) x ∈ rise (derivative a w).act R := by
  let d := (WeakAction.differential a w).comp (part S)
  let e : noncompact S.space →ₗ[ℝ] E :=
    { toFun y := d y x
      map_add' y z := by rw [map_add]; rfl
      map_smul' c y := by rw [map_smul]; rfl }
  let T := rise (derivative a w).act R
  change e Y ∈ T.restrictScalars ℝ
  rw [← (realBasis S.space).sum_repr Y,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  change WeakAction.operator a w (part S (realBasis S.space i)) x ∈ T
  rw [part_basis]
  change (derivative a w).atLine i x ∈ T
  obtain ⟨b,hb⟩ := line_coordinate a (derivative a w) i
  rw [← hb]
  exact mem_rise _ hx

end BMSZ.Theory.GoodIntegral.Generation
