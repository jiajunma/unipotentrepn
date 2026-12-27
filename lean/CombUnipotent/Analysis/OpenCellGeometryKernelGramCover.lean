import CombUnipotent.Analysis.OpenCellGeometryKernelGramNative

/-! # A finite covering of the defining matrix group still gives a proper height -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel Packing MeasureTheory Filter Topology ContDiff
open scoped Classical InnerProductSpace

namespace Gram

theorem proper_cover {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace H] [T2Space H] [ContinuousMul H] [WeaklyLocallyCompactSpace H]
    (p : G →* H) (hc : Continuous p) (ho : Function.Surjective p)
    (hf : IsCompact (p.ker : Set G)) : IsProperMap p := by
  have h := p.isOpenMap_of_sigmaCompact ho hc
  choose u hu using ho
  choose K hk hK using fun y ↦ exists_compact_mem_nhds (u y)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,fun C hC ↦ ?_⟩
  have he (y : H) (_ : y ∈ C) : p '' K y ∈ 𝓝 y := by
    simpa only [hu] using h.image_mem_nhds (hK y)
  obtain ⟨J,_,hJ⟩ := hC.elim_nhds_subcover _ he
  let m (z : G × G) := z.1 * z.2
  have ht : IsCompact (⋃ y ∈ J, m '' (K y ×ˢ (p.ker : Set G))) :=
    J.finite_toSet.isCompact_biUnion fun y _ ↦ ((hk y).prod hf).image
      (continuous_fst.mul continuous_snd)
  apply ht.of_isClosed_subset (hC.isClosed.preimage hc)
  intro g hg
  obtain ⟨y,hy,k,hk',e⟩ := Set.mem_iUnion₂.mp (hJ hg)
  refine Set.mem_iUnion₂.mpr ⟨y,hy,(k,k⁻¹*g),⟨hk',?_⟩,by simp [m]⟩
  change p (k⁻¹*g) = 1
  rw [map_mul,map_inv,e,inv_mul_cancel]

end Gram
end BMSZ.Analysis.OpenCell.Induction
