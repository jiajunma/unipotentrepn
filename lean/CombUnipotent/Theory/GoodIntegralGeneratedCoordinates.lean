import CombUnipotent.Theory.GoodIntegralGeneratedGood
import CombUnipotent.Theory.GoodOscillatorLie
import CombUnipotent.Analysis.IntegralFockRealBasis

/-! # Noncompact operators are coordinate derivatives -/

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

theorem coefficients_onto {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) : Function.Surjective (coefficients C) := by
  intro c
  let b := (Fock.pairing C).toDual (Fock.pairing_nondegenerate C)
  let X := (vectors C).equivFun.symm c
  obtain ⟨z,hz⟩ := (b X).exists_extend
  refine ⟨z,?_⟩
  change (vectors C).equivFun (b.symm (z.comp C.p.subtype)) = c
  rw [hz,LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] in
/-- A coordinate gives the operator along each individual basis line. -/
theorem line_coordinate (d : Moment.Differential (S.native.paths a.finite) π)
    (i : Index S.space) : ∃ b, d.act b = d.atLine i := by
  obtain ⟨b,hb⟩ := coefficients_onto S.space (fun j ↦ if j = i then 1 else 0)
  refine ⟨b,?_⟩
  change ∑ j, coefficients S.space b j • d.atLine j = d.atLine i
  simp [hb]

end BMSZ.Theory.GoodIntegral.Generation
