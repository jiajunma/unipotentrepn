import CombUnipotent.Analysis.OpenCellCompactConjugateNative

/-! # The smooth coordinate change induced by a small matrix displacement -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixBox
open ContinuousLinearMap
variable {K A E : Type*} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : K →* A} {u : E → K} {v : A → E}

variable [FiniteDimensional ℝ E]
  (S : Extension.MatrixFrame T u) (hT : Continuous T) (hu : Continuous u) (hz : u 0 = 1)
  (hs : ContDiff ℝ ∞ (T ∘ u))

include hT hu hz hs S in
omit [IsTopologicalGroup K] in
theorem retract :
    ∃ v : A → E, v 1 = 0 ∧ ContDiffAt ℝ ∞ v 1 ∧
      (∀ᶠ k in 𝓝 1, u (v (T k)) = k) ∧ ∀ᶠ x in 𝓝 0, v (T (u x)) = x := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨v,hv,hvd,h⟩ := S.retract hT hu hz hs
  refine ⟨v,hv,hvd,h,?_⟩
  let f := S.proj ∘ T ∘ u
  let e := S.tangent.toOpenPartialHomeomorph f
  have he : e.source ∈ 𝓝 (0:E) :=
    e.open_source.mem_nhds S.tangent.mem_toOpenPartialHomeomorph_source
  have ht : Tendsto u (𝓝 0) (𝓝 1) := hz ▸ hu.tendsto 0
  have hl : Tendsto (v ∘ T ∘ u) (𝓝 0) (𝓝 0) :=
    (show Tendsto v (𝓝 1) (𝓝 0) by simpa only [hv] using hvd.continuousAt.tendsto).comp
      ((show Tendsto T (𝓝 1) (𝓝 1) by simpa using hT.tendsto 1).comp ht)
  filter_upwards [he,hl he,ht.eventually h] with x hx hx' hux
  exact e.injOn hx' hx (congrArg (S.proj ∘ T) hux)

omit [TopologicalSpace K] [IsTopologicalGroup K] [FiniteDimensional ℝ E] in
theorem shift (hs : ContDiff ℝ ∞ (T ∘ u)) (hz : u 0 = 1)
    (hv : ContDiffAt ℝ ∞ v 1) :
    ContDiffAt ℝ 1 (fun p : A × E ↦ v (p.1 * T (u p.2))) (1,0) := by
  have hm : ContDiff ℝ ∞ (fun p : A × E ↦ p.1 * T (u p.2)) :=
    contDiff_fst.mul (hs.comp contDiff_snd)
  exact (show ContDiffAt ℝ 1 v ((1:A) * T (u 0)) by
    simpa only [hz,map_one,one_mul] using hv.of_le (m := 1) (by simp)).comp (1,0) (f := fun p : A × E ↦ p.1 * T (u p.2))
      (hm.contDiffAt.of_le (by simp))

end MatrixBox

end Compact
end BMSZ.Analysis.OpenCell
