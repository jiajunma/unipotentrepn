import CombUnipotent.Analysis.OpenCellCompactSiegelHaar

/-! # Properness of a group map with closed matrix image and compact kernel -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Siegel
variable {G R : Type*} [Group G] [Monoid R]

@[instance_reducible] def rangeGroup (T : G →* R) : Group (MonoidHom.mrange T) where
  inv x := T.mrangeRestrict (Classical.choose (T.mrangeRestrict_surjective x))⁻¹
  inv_mul_cancel x := by
    let z := Classical.choose (T.mrangeRestrict_surjective x)
    have hz : T.mrangeRestrict z = x := Classical.choose_spec (T.mrangeRestrict_surjective x)
    change T.mrangeRestrict z⁻¹ * x = 1
    conv => lhs; rhs; rw [← hz]
    rw [← map_mul,inv_mul_cancel,map_one]

theorem proper [TopologicalSpace G] [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace R] [T2Space R] [ContinuousMul R] [LocallyCompactSpace R]
    (T : G →* R) (ht : Continuous T) (hc : IsClosed (Set.range T))
    (hk : IsCompact {x | T x = 1}) : IsProperMap T := by
  let := rangeGroup T
  have h : IsClosed (MonoidHom.mrange T : Set R) := hc
  have : LocallyCompactSpace (MonoidHom.mrange T) := h.locallyCompactSpace
  have he : (T.mrangeRestrict.ker : Set G) = {x | T x = 1} := by
    ext x
    exact ⟨fun hx ↦ congrArg Subtype.val (show T.mrangeRestrict x = 1 from hx),
      fun hx ↦ Subtype.ext hx⟩
  have : ContinuousMul (MonoidHom.mrange T) := by
    constructor
    exact ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk (fun x ↦ (x.1*x.2).prop)
  have hp := Induction.Gram.proper_cover T.mrangeRestrict
    (ht.subtype_mk fun _ ↦ Set.mem_range_self _) T.mrangeRestrict_surjective (he.symm ▸ hk)
  exact h.isClosedEmbedding_subtypeVal.isProperMap.comp hp

end Siegel
end Compact
end BMSZ.Analysis.OpenCell
