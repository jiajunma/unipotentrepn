import CombUnipotent.Theory.WavefrontColumnTestAverage

/-! # Restriction of the radical integral to a compact subtype -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open GoodIntegral.Directional GoodIntegral.Directional.Schwartz
open Filter Topology MeasureTheory BoundedContinuousFunction
open scoped Classical ContDiff

variable {N : Type} [TopologicalSpace N] [T2Space N] [MeasurableSpace N]
  [OpensMeasurableSpace N] (dn : Measure N) [IsFiniteMeasureOnCompacts dn]
  {S : Set N}

theorem compact_restriction (hs : IsCompact S) :
    IsFiniteMeasure (dn.comap (Subtype.val : S → N)) := by
  refine ⟨?_⟩
  rw [Measure.comap_apply _ Subtype.val_injective
    (MeasurableEmbedding.subtypeVal hs.measurableSet).measurableSet_image' _
    MeasurableSet.univ,Set.image_univ,Subtype.range_val]
  exact hs.measure_lt_top

omit [IsFiniteMeasureOnCompacts dn] in
theorem restrict_integral (hs : IsCompact S) (f : N → ℂ) (he : ∀ n ∉ S, f n = 0) :
    (∫ n : S, f n.val ∂dn.comap Subtype.val) = ∫ n, f n ∂dn := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := dn) he]
  let : MeasureSpace N := ⟨dn⟩
  exact integral_subtype hs.measurableSet f

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
