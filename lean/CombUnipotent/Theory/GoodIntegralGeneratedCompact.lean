import CombUnipotent.Theory.GoodIntegralGeneratedAxes

/-! # Compact infinitesimal directions preserve finite compact spans -/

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

theorem in_compact (Y : real S.space) (hy : S.space.theta Y.val = Y.val)
    (t : ℝ) : motion a (toTangent S Y) t ∈ S.native.K := by
  obtain ⟨k,hk⟩ := exp_mem S.matrix ((real S.space).smul_mem t Y.prop)
    (by rw [LinearMap.map_smul_of_tower,hy])
  have he : S.native.cover.proj (motion a (toTangent S Y) t) = k.val := by
    apply mat_injective S.matrix
    rw [hk,map_smul]
    exact (lifts a (toTangent S Y)).choose_spec.2 t
  change S.native.cover.proj _ ∈ S.matrix.compact
  rw [he]
  exact k.prop

omit [SeparatingDual ℂ E] in
theorem compact_operator [T2Space E] (Y : real S.space) (hy : S.space.theta Y.val = Y.val)
    {R : Submodule ℂ E} (h : Preserves S.native.K.subtype π R)
    (f : FiniteDimensional ℂ R) {x : E} (hx : x ∈ R) :
    WeakAction.operator a w (toTangent S Y) x ∈ R := by
  have := separating_quotient R.isClosed_of_finiteDimensional
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have he (t : ℝ) : (L.comp R.mkQL) (π (motion a (toTangent S Y) t) x) = 0 := by
    have hz : R.mkQL (π (motion a (toTangent S Y) t) x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (h ⟨_,in_compact a Y hy t⟩ x hx)
    rw [ContinuousLinearMap.comp_apply,hz,map_zero]
  have hd := WeakAction.operator_test a w (toTangent S Y) x (L.comp R.mkQL)
  simp only [he] at hd
  rw [map_zero]
  exact hd.unique (hasDerivAt_const _ _)

end BMSZ.Theory.GoodIntegral.Generation
