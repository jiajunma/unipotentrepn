import CombUnipotent.Analysis.OpenCellCompactCanonicalPlane

/-! # Continuous sections and point evaluations from compact restriction -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace Values
variable {J K H : Type*} [Group J] [Group K] [Group H]
  [TopologicalSpace J] [IsTopologicalGroup J] [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace H] [IsTopologicalGroup H]
  {P : Subgroup J} {i : K →* J} {b : H →* J}
  {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  {l : F →L[ℂ] C(K,ℂ)} {v : F → H → ℂ} {c : P →* ℂ}
  (L : Values P i b l v) (hP : IsClosed (P : Set J)) (hi : Continuous i)
  (h : ∀ x : J, ∃ t : P, ∃ k, x = t * i k)
  (hc : Continuous c) (he : ∀ t : P, L.scalar t = c t)

include L hP hi h hc he in
omit [IsUniformAddGroup F] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem continuous (x : F) : Continuous (L.value x) := by
  have hq := (Iwasawa.factor_closed hP hi).isQuotientMap
    (Iwasawa.factor_continuous P hi) (Iwasawa.factor_onto h)
  rw [hq.continuous_iff]
  have e : L.value x ∘ Iwasawa.factor P i = fun z : P × K ↦ c z.1*l x z.2 := by
    funext z
    rw [Function.comp_apply,Iwasawa.factor,L.left _ z.1.prop,he,L.compact]
  rw [e]
  exact (hc.comp continuous_fst).mul ((l x).continuous.comp continuous_snd)

include L h in
omit [TopologicalSpace J] [IsTopologicalGroup J] [TopologicalSpace H] [IsTopologicalGroup H]
  [IsUniformAddGroup F] [CompactSpace K] in
theorem at_point (y : H) : ∃ ev : F →L[ℂ] ℂ, ∀ x, ev x = v x y := by
  obtain ⟨t,k,ht⟩ := h (b y)
  refine ⟨(L.scalar t) • (ContinuousMap.evalCLM ℂ k).comp l,fun x ↦ ?_⟩
  change L.scalar t * l x k = _
  rw [← L.target,ht,L.left _ t.prop,L.compact]

end Values
end Compact
end BMSZ.Analysis.OpenCell
