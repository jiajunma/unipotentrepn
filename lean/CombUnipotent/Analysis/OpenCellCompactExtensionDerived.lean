import CombUnipotent.Analysis.OpenCellCompactExtensionInverse

/-! # Right Lie derivatives constructed in a matrix product chart -/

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set (ℝ → H)}
  {u : E → H}
  [CompleteSpace E] {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {B : H →* (D →L[ℝ] D)}
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [T2Space F] [CompleteSpace F] [FirstCountableTopology F]
  {W : F → H → ℂ} {ρ : H →* (F →L[ℂ] F)}
  {ev : H → F →L[ℂ] ℂ}

theorem Product.derived (h : Product V u) (S : MatrixFrame B u) (hB : Continuous B)
    (hc : ∀ z, Continuous (W z)) (he : ∀ h z, ev h z = W z h)
    (hr : ∀ k h z, W (ρ k z) h = W z (h*k))
    (hw : ∀ d ∈ V, Closure.Smooth (ρ ∘ d)) : Derived B W := by
  obtain ⟨v,hv,_,hright,hd⟩ := S.inverse hB.continuousAt h.continuous.continuousAt h.zero
  intro x
  obtain ⟨L,hL,hγ⟩ := h.derivative hc he hr hw x
  refine ⟨fun y ↦ (L y).comp (S.rank.symm.toLinearEquiv.toLinearMap.comp S.proj.toLinearMap),
    fun Y ↦ hL _,?_⟩
  intro y γ Y h₀ h₁ h₂
  have h0 : (v ∘ γ) 0 = 0 := by rw [Function.comp_apply,h₀,hv]
  apply (hγ y (v ∘ γ) _ h0 (hd γ Y h₀ h₂)).congr_of_eventuallyEq
  have hc' : Tendsto γ (𝓝 0) (𝓝 1) := h₀ ▸ h₁.tendsto
  filter_upwards [hc'.eventually hright] with t ht
  rw [Function.comp_apply,ht]

end Extension
end Compact
end BMSZ.Analysis.OpenCell
