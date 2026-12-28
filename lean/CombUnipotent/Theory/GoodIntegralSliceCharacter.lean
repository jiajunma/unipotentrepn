import CombUnipotent.Theory.GoodIntegralSliceNative

/-! # Smooth character values in ambient matrix coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {B : G →* (D →L[ℝ] D)} {S : Subgroup G} {V : Submodule ℝ (D →L[ℝ] D)}

open Cayley OneParam

theorem Model.chart (m : Model B V) :
    ∃ u : V → G, Extension.Product {d | Direction d} u ∧
      HasStrictFDerivAt (B ∘ u) V.subtypeL 0 ∧ Nonempty (Extension.MatrixFrame B u) := by
  obtain ⟨u,hu,hd⟩ := OneParam.word B V m.proper.isClosedMap m.finite m.line
  rw [OneParam.all B m.proper.continuous] at hu
  exact ⟨u,hu,hd,Cayley.frame V B u m.proper.continuous (local_inj m.finite) m.near hd⟩

/-- A continuous character of this group has a smooth extension
in the matrix variables near each specified lift. -/
theorem Model.character (m : Model B V) {χ : G →* ℂ} (hχ : Continuous χ) (g : G) :
    ∃ f : (D →L[ℝ] D) → ℂ, ContDiffAt ℝ ∞ f (B g) ∧ ∀ᶠ h in 𝓝 g, f (B h) = χ h := by
  obtain ⟨u,hu,_,⟨c⟩⟩ := m.chart
  have := FiniteDimensional.completeSpace ℝ D
  have := FiniteDimensional.completeSpace ℝ V
  have hb := m.proper.continuous
  obtain ⟨v,_,hv,he⟩ := c.retract hb hu.continuous hu.zero (word_regular hb hu)
  let L := ContinuousLinearMap.mul ℝ (D →L[ℝ] D) (B g⁻¹)
  have hL : L (B g) = 1 := by
    change B g⁻¹ * B g = 1
    rw [← map_mul,inv_mul_cancel,map_one]
  refine ⟨fun x ↦ χ g * χ (u (v (L x))),?_,?_⟩
  · have hc : ContDiffAt ℝ ∞ v (L (B g)) := hL.symm ▸ hv
    exact contDiffAt_const.mul ((word_regular hχ hu).contDiffAt.comp _ (hc.comp _ L.contDiff.contDiffAt))
  · have ht : Tendsto (fun h ↦ g⁻¹ * h) (𝓝 g) (𝓝 1) :=
      (continuous_const.mul continuous_id).tendsto' g _ (inv_mul_cancel g)
    filter_upwards [ht.eventually he] with h hh
    change χ g * χ (u (v (B g⁻¹ * B h))) = χ h
    rw [← map_mul B,hh,← map_mul,mul_inv_cancel_left]

end Slice

end BMSZ.Theory.GoodIntegral.Directional
