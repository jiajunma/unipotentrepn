import CombUnipotent.Analysis.OpenCellGeometryKernelGramRealization

/-! # Properness of both subgroup maps -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel Packing MeasureTheory Filter Topology ContDiff
open scoped Classical InnerProductSpace

namespace Gram

theorem proper_range {S H : Type*} [Group S] [Group H] [TopologicalSpace S]
    [IsTopologicalGroup S] [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [WeaklyLocallyCompactSpace H]
    (p : S →* H) (hc : Continuous p) (hr : IsClosed (p.range : Set H))
    (hf : IsCompact (p.ker : Set S)) : IsProperMap p := by
  have : WeaklyLocallyCompactSpace p.range := hr.weaklyLocallyCompactSpace
  have he : (p.rangeRestrict.ker : Set S) = (p.ker : Set S) := by
    ext x
    exact ⟨fun h ↦ congrArg Subtype.val h,fun h ↦ Subtype.ext h⟩
  have h := proper_cover p.rangeRestrict (hc.subtype_mk _) p.rangeRestrict_surjective (he ▸ hf)
  exact hr.isClosedEmbedding_subtypeVal.isProperMap.comp h

variable {H S I Y₀ V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group S] [TopologicalSpace Y₀] [T2Space Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}
variable [T2Space H]

theorem proper_small [TopologicalSpace S] [IsTopologicalGroup S]
    [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S] [WeaklyLocallyCompactSpace H]
    (Q : Cosets P η θ) (hp : Continuous pr) (hc : Continuous η)
    (hf : IsCompact (η.ker : Set S)) : IsProperMap η := by
  refine proper_range η hc ?_ hf
  have he : (η.range : Set H) = pr ⁻¹' {pr 1} := by
    ext y
    change (∃ s, η s = y) ↔ pr y = pr 1
    rw [Q.quotient]
    exact exists_congr fun s ↦ by rw [mul_one,eq_comm]
  rw [he]
  exact isClosed_singleton.preimage hp

variable {G U D : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)} {ι : G →* H}

omit [IsTopologicalGroup H] in
theorem proper_middle [WeaklyLocallyCompactSpace H]
    (Y : Blocks A B ι η) (ha : IsProperMap (graph A)) (hb : Continuous (graph B))
    (hi : Continuous ι) : IsProperMap ι := by
  let c := fun m : D →L[ℝ] D ↦ Y.p.comp (m.comp Y.j)
  let f := fun h ↦ (c (B h),c (B h⁻¹))
  have hc : Continuous f :=
    (continuous_const.clm_comp (hb.fst.clm_comp continuous_const)).prodMk
      (continuous_const.clm_comp (hb.snd.clm_comp continuous_const))
  have he (g) : c (B (ι g)) = A g := by simpa only [map_one,mul_one] using Y.compress g 1
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hi,fun K hk ↦ ?_⟩
  refine (ha.isCompact_preimage (hk.image hc)).of_isClosed_subset (hk.isClosed.preimage hi) ?_
  exact fun g hg ↦ ⟨ι g,hg,by simp only [f,← map_inv ι,he,graph]⟩

end Gram
end BMSZ.Analysis.OpenCell.Induction
