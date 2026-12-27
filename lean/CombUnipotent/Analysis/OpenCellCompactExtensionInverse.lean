import CombUnipotent.Analysis.OpenCellCompactExtensionWord

/-! # A matrix coordinate criterion for a local inverse -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {R : H → A} {u : E → H}

/-- The selected entries distinguish the nearby matrices and the coordinate
derivative in these entries is invertible. This permits finite covering kernels. -/
structure MatrixFrame (R : H → A) (u : E → H) where
  proj : A →L[ℝ] E
  rank : E ≃L[ℝ] E
  local_inj : ∃ s ∈ 𝓝 (1 : H), Set.InjOn (proj ∘ R) s
  tangent : HasStrictFDerivAt (proj ∘ R ∘ u) (rank : E →L[ℝ] E) 0

omit [IsTopologicalGroup H] in
theorem MatrixFrame.inverse [CompleteSpace E] (S : MatrixFrame R u)
    (hR : ContinuousAt R 1) (hu : ContinuousAt u 0) (h0 : u 0 = 1) :
    ∃ v : H → E, v 1 = 0 ∧ ContinuousAt v 1 ∧
      (∀ᶠ h in 𝓝 1, u (v h) = h) ∧
      ∀ (γ : ℝ → H) Y, γ 0 = 1 → HasDerivAt (R ∘ γ) Y 0 →
        HasDerivAt (v ∘ γ) (S.rank.symm (S.proj Y)) 0 := by
  let a := S.proj ∘ R
  let f := a ∘ u
  let w := S.tangent.localInverse f S.rank 0
  have ha : Tendsto a (𝓝 1) (𝓝 (f 0)) := by
    simp only [f,Function.comp_apply,h0]
    exact S.proj.continuous.continuousAt.comp hR
  have ht : Tendsto (w ∘ a) (𝓝 1) (𝓝 0) := S.tangent.localInverse_tendsto.comp ha
  have hz : (w ∘ a) 1 = 0 := by
    change w (a 1) = 0
    rw [← h0]
    exact S.tangent.localInverse_apply_image
  refine ⟨w ∘ a,hz,by rw [ContinuousAt,hz]; exact ht,?_,?_⟩
  · obtain ⟨s,hs,hi⟩ := S.local_inj
    have he : Tendsto (u ∘ w ∘ a) (𝓝 1) (𝓝 1) := (show Tendsto u (𝓝 0) (𝓝 1) from h0 ▸ hu.tendsto).comp ht
    filter_upwards [he hs,hs,ha.eventually S.tangent.eventually_right_inverse]
      with h hu' hh h'
    exact hi hu' hh h'
  · intro γ Y hγ hd
    have hv : HasFDerivAt w (S.rank.symm : E →L[ℝ] E) ((a ∘ γ) 0) := by
      rw [Function.comp_apply,hγ,← h0]
      exact S.tangent.to_localInverse.hasFDerivAt
    exact hv.comp_hasDerivAt 0 (S.proj.hasFDerivAt.comp_hasDerivAt 0 hd)

end Extension
end Compact
end BMSZ.Analysis.OpenCell
