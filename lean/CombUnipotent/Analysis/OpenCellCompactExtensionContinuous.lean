import CombUnipotent.Analysis.OpenCellCompactExtensionChart

/-! # Continuity at the boundary of the open orbit -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {J H : Type*} [Group J] [Group H] {P : Subgroup J} {b : H →* J}
variable {K R : Type*} [Group K] {i : K →* J} {y : R → H} {w : R → ℝ}
  {c : P →* ℂ} {u : J → ℂ} {f : H → ℂ}
variable [TopologicalSpace R] [TopologicalSpace J] [TopologicalSpace K] [TopologicalSpace H]
  [IsTopologicalGroup J] [IsTopologicalGroup H] [CompactSpace K] [T2Space K]
  [BaireSpace J] [T2Space J] [SigmaCompactSpace P] [SigmaCompactSpace H]
  (A : Atlas b c i y w)
include A

omit [BaireSpace J] [T2Space J] [SigmaCompactSpace P] [SigmaCompactSpace H]
  [IsTopologicalGroup H] in
theorem Atlas.outside (h : Section b c u) (hf : Fast y w (u ∘ b))
    {k : K} (hk : i k ∉ cell P b) : ContinuousAt (u ∘ i) k := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := A.tail h hf hε
  let D := {r : K × R | i r.1 * (b (y r.2))⁻¹ ∈ P}
  have hd : IsClosed D := A.closed.preimage
    ((A.compact.comp continuous_fst).mul ((A.subgroup.comp
      (A.representatives.comp continuous_snd)).inv))
  let S := (Set.univ ×ˢ {z | w z ≤ M}) ∩ D
  have hs : IsCompact S := (isCompact_univ.prod (A.proper M)).inter_right hd
  have hn : k ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨_,z⟩,⟨_,he⟩,rfl⟩
    exact hk ⟨⟨_,he⟩,y z,(inv_mul_cancel_right _ _).symm⟩
  filter_upwards [(hs.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn] with l hl
  rw [Function.comp_apply,Function.comp_apply,h.outside _ hk,dist_zero_right]
  by_contra! he
  obtain ⟨z,hz,h⟩ := hM l he
  exact hl ⟨(l,z),⟨⟨trivial,hz⟩,h⟩,rfl⟩

theorem Atlas.continuous (h : Section b c u) (hf : Fast y w (u ∘ b))
    (hc : Continuous (u ∘ b)) : Continuous (u ∘ i) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  by_cases hk : i k ∈ cell P b
  · exact (inside A.isOpen A.subgroup A.character hc (fun t _ ↦ h.left t _) hk).comp
      A.compact.continuousAt
  exact A.outside h hf hk

end Extension
end Compact
end BMSZ.Analysis.OpenCell
