import CombUnipotent.Theory.MixedIntegralPairSimple

/-! # Taking the projective completion before the inner integration -/

noncomputable section
namespace BMSZ.Theory.MixedIntegral
open MeasureTheory Analysis InducedUnitary
open scoped Classical ComplexConjugate InnerProductSpace

namespace CompactPair
variable {G H K : Type} [Group G] [Group H]
    {X : Action G} {Y : Action H}
    [TopologicalSpace K] [CompactSpace K]
    (s : X.V →L[ℂ] C(K,ℂ)) (D : Metric Y)

theorem continuous_elementary : Continuous (elementary s D) := by
  let p := (normSeminorm ℂ C(K,D.hilbert.E)).comp (elementary s D)
  let u := (normSeminorm ℂ C(K,ℂ)).comp s.toLinearMap
  have hu : Continuous u := s.continuous.norm
  have hp : Continuous p := Seminorm.continuous_of_le
    (Projective.continuous_projective hu D.hilbert.continuous_gauge)
    (Projective.le_gauge (fun x y ↦ elementary_norm s D x y))
  refine continuous_iff_continuousAt.mpr fun z ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [← map_sub]
  have h : Continuous fun w ↦ p (w-z) := hp.comp (continuous_id.sub continuous_const)
  have h' := h.tendsto z
  rw [sub_self,map_zero] at h'
  exact h'

def sectionMap : CompletedTensor X.V Y.V →L[ℂ] C(K,D.hilbert.E) :=
  (show Projective X.V Y.V →L[ℂ] C(K,D.hilbert.E) from
    ⟨elementary s D,continuous_elementary s D⟩).fromCompletion

theorem sectionMap_pure (x : X.V) (y : Y.V) (k : K) :
    sectionMap s D (pureTensor x y) k = s x k • D.hilbert.embed y := by
  let E : Projective X.V Y.V →L[ℂ] C(K,D.hilbert.E) := ⟨elementary s D,continuous_elementary s D⟩
  change E.fromCompletion _ k = _
  rw [pureTensor,E.fromCompletion_apply_coe]
  rfl

end CompactPair
end BMSZ.Theory.MixedIntegral
