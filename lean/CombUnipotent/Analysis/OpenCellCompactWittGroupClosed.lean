import CombUnipotent.Analysis.OpenCellCompactWittGroupAssembly

/-! # Closed defining maps and the closed small subgroup -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Induction
namespace WittParabolic
variable {H U D Z I : Type*} [Group H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {B : H →* (D →L[ℝ] D)}
namespace Coordinates
variable (W : Coordinates B U Z I)


variable [TopologicalSpace H] (hB : Continuous B)

omit [TopologicalSpace H] in
theorem closed_range (W : Coordinates B U Z I) : IsClosed (Set.range B) := by
  have he : Set.range B =
      (⋂ x, ⋂ y, {f | W.M.form (f x) (f y) = W.M.form x y}) ∩
        ⋂ i, ⋂ x, {f | f (W.b i x) = W.b i (f x)} := by
    ext f
    simp only [Set.mem_range,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨W.preserve g,fun i ↦ W.commute i g⟩
    · rintro ⟨hp,ho⟩
      obtain ⟨h,hh⟩ := W.lift f.toLinearMap ho hp
      exact ⟨h,ContinuousLinearMap.ext hh⟩
  rw [he]
  apply IsClosed.inter
  · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq ((W.M.R.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_id.clm_apply continuous_const)).inner
          (continuous_id.clm_apply continuous_const)) continuous_const
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun x ↦
      isClosed_eq (continuous_id.clm_apply continuous_const)
        ((W.b i).continuous_of_finiteDimensional.comp (continuous_id.clm_apply continuous_const))

include hB in
theorem closed_small (W : Coordinates B U Z I) : IsClosed (W.small : Set H) := by
  have he : (W.small : Set H) =
      (⋂ z, {h | B h (W.l z) ∈ W.l.toLinearMap.range}) ∩
        ⋂ x, {h | B h (W.j x) - W.j x ∈ W.l.toLinearMap.range} := by
    ext h
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hf,hg⟩
      refine ⟨fun z ↦ ?_,fun x ↦ ?_⟩
      · obtain ⟨w,hw⟩ := (show W.Stable h from hf) z
        exact ⟨w,hw.symm⟩
      · obtain ⟨z,hz⟩ := hg x
        exact ⟨z,by rw [hz,add_sub_cancel_left];rfl⟩
    · rintro ⟨hf,hg⟩
      refine ⟨(show W.Stable h from fun z ↦ ?_),fun x ↦ ?_⟩
      · obtain ⟨w,hw⟩ := hf z
        exact ⟨w,hw.symm⟩
      · obtain ⟨z,hz⟩ := hg x
        exact ⟨z,(sub_eq_iff_eq_add').mp hz.symm⟩
  rw [he]
  exact IsClosed.inter
    (isClosed_iInter fun z ↦ W.l.toLinearMap.range.isClosed_of_finiteDimensional.preimage
      (hB.clm_apply (continuous_const (y := W.l z))))
    (isClosed_iInter fun x ↦ W.l.toLinearMap.range.isClosed_of_finiteDimensional.preimage
      ((hB.clm_apply (continuous_const (y := W.j x))).sub continuous_const))

variable [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
include hB in
theorem proper (W : Coordinates B U Z I) : IsProperMap B := by
  obtain ⟨z,hz⟩ := W.cover
  have hf : {x | B x = 1}.Finite :=
    ((Set.finite_singleton z).insert 1).subset (fun x hx ↦ hz x hx)
  exact Diagonal.Forms.proper_matrix B hB W.closed_range hf.isCompact

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
