import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzCover

/-! # Compact scalar sections lie in the image of Schwartz induction -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
open ContDiff

variable {H S I Y₀ V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group S] [TopologicalSpace S]
  [TopologicalSpace Y₀] [T2Space Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  {ev : H → F →L[ℂ] ℂ} [FiniteDimensional ℝ V]
variable {D T : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {B : H →* (D →L[ℝ] D)}
  {J : Type*} {q : J → T → H}
variable [MeasurableSpace S] {ds : Measure S}

/-- The compact test functions of the scalar Schwartz induction. The
maps q parametrize smooth test charts of the ambient group. -/
def CompactImage (ds : Measure S) (η : S →* H) (θ : S → ℂ) (q : J → T → H)
    (ev : H → F →L[ℂ] ℂ) : Prop :=
  ∀ u : H → ℂ, HasCompactSupport u → (∀ j, ContDiff ℝ ∞ (u ∘ q j)) →
    ∃ v, ∀ h, ev h v = average ds η θ u h

variable [IsTopologicalGroup S] [OpensMeasurableSpace S] [MeasurableMul S]
  [ds.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ds] [ds.IsOpenPosMeasure]
  [T2Space H] [FiniteDimensional ℝ D]


theorem CompactImage.contains (h : CompactImage ds η θ q ev) (Q : Cosets P η θ)
    (C : SmoothCharts P B q) (hp : IsProperMap (graph B)) (he : IsProperMap η) :
    P.Contains ev := by
  let e := stdOrthonormalBasis ℝ D
  have ht := proper_radial e hp
  obtain ⟨b,hb,hk,hn⟩ := normalized ds ht he
  apply Realizes.contains
  intro i f hf hd
  obtain ⟨v,hv⟩ := h _ (Q.support_patch he ht hk i hf) (C.patch e i hb hf hd)
  exact ⟨v,fun y ↦ (hv y).trans (Q.recover hn i hf hd y)⟩

end Packing
end BMSZ.Analysis.OpenCell.Induction
