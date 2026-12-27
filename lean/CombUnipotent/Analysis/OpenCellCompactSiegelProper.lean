import CombUnipotent.Analysis.OpenCellCompactSiegelRange

/-! # Properness at the identity in matrix coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)

theorem decode_cont : ContinuousOn (decode (D := D)) (Set.range S.coord) := by
  rintro z ⟨p,rfl⟩
  have ha : ContinuousAt (fun z : D.levi × D.rad ↦ z.1.val) (S.coord p) :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt
  have hy : ContinuousAt (fun z : D.levi × D.rad ↦ z.2.val) (S.coord p) :=
    (continuous_subtypeVal.comp continuous_snd).continuousAt
  have hi : ContinuousAt Ring.inverse (S.coord p).1.val :=
    NormedRing.inverse_continuousAt (S.topUnit p)
  have hb := (adjoint.continuous.continuousAt.comp (hi.comp (f := fun z : D.levi × D.rad ↦ z.1.val) ha)).clm_comp
    (continuousAt_const (y := snd ℝ U U))
  have hc := ha.clm_comp (continuousAt_const (y := fst ℝ U U))
  exact (((ContinuousLinearMap.prodL (𝕜 := ℝ) ℝ).continuous.continuousAt.comp
    ((hc.add (hy.clm_comp hb)).prodMk hb))).continuousWithinAt

theorem proper_local : ∃ U, IsCompact U ∧ U ∈ 𝓝 (S.coord 1) ∧ IsCompact (S.coord ⁻¹' U) := by
  obtain ⟨K,hk,hm,hs⟩ := exists_compact_subset S.open_range (Set.mem_range_self (1:P))
  refine ⟨K,hk,mem_interior_iff_mem_nhds.mp hm,?_⟩
  apply (S.proper.isCompact_preimage (hk.image_of_continuousOn (S.decode_cont.mono hs))).of_isClosed_subset
    (hk.isClosed.preimage S.coord_cont)
  exact fun p hp ↦ ⟨S.coord p,hp,S.decode_coord p⟩

end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
