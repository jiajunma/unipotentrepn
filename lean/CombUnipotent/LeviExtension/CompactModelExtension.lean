import CombUnipotent.Analysis.OpenCellCompactCharacterSections
import CombUnipotent.Analysis.OpenCellCompactProduce
import CombUnipotent.Analysis.OpenCellCompactExtensionAverage
import CombUnipotent.Analysis.OpenCellInductionElementary

/-! # The average on the original untwisted section model -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open Analysis Analysis.OpenCell Analysis.OpenCell.Compact MeasureTheory UniformSpace
open Induction Induction.Packing Kernel
variable {G H E F W : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W 1 ρ}

variable {U D : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {S : Type} [Group S] {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {I₀ X₀ : Type} [TopologicalSpace X₀] [CompactSpace X₀]
  {Z : Type} [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace S]
  [IsTopologicalGroup S] [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] {ds : Measure S} [ds.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts ds] [SFinite ds] {θ : S → ℂ}

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [IsUniformAddGroup E] [PolynormableSpace ℂ F] [CompleteSpace F]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology W]
  [TopologicalSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  [IsTopologicalGroup G]
  [IsFiniteMeasureOnCompacts μ]
  {X Y₀ I : Type} [TopologicalSpace X] [TopologicalSpace Y₀]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Group X] [T2Space H] [FirstCountableTopology H]
  [FiniteDimensional ℝ U]

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J₀ : Type} {q : J₀ → T → H} {κ : X →* H}

variable {L : Type} [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  [ContinuousSMul ℂ L] [CompleteSpace L] [FirstCountableTopology L] [T2Space F]

variable {Z₀ : Type} [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀]

variable
  {Q₀ : Gram.Parabolic ι η κ} {Y : Gram.Witt Q₀ A B Z₀}
  {K : Picture M X} {pr : H → Y₀} {P : Bundle pr I V}

set_option maxHeartbeats 1200000 in
/-- The diagonal character has already been included in the coefficient
representation. In particular the continuity and rapid estimates use that
very action. -/
theorem chart_extension (R : GeometricSections K Y ds θ q P L I₀ X₀ Z)
    (hA : IsProperMap (graph A)) (hB : IsProperMap (graph B))
    (hη : IsProperMap η) (hi : Continuous ι)
    (hc : Continuous θ) (hθ : Packing.Polynomial B η θ)
    (hρ : ∀ v, Continuous fun g ↦ ρ g v)
    (hm : Moderate A ρ) :
    Nonempty (Induction.Extension μ M) := by
  have := Packing.locallyCompact hB
  have hι := Gram.proper_middle Y.blocks hA hB.continuous hi
  obtain ⟨ev,hv⟩ := R.source.points hB hη hθ hc
  have hel : M.PureContinuous := by
    refine Induction.Model.elementary_orbits R.tests R.topology R.support R.left hi ?_
      continuous_const hρ
    intro f
    obtain ⟨u,hu,hd,e⟩ := R.source.induced f
    rw [show M.value f = average ds η θ u from funext e]
    exact Compact.Extension.average_continuous (Y := Y) hB hη hθ hc hd hu
  obtain ⟨T⟩ := rapid_of_induced (μ := μ) Y.blocks hB hη hθ hc
    R.source.induced R.left ev hv R.tests R.support R.topology hι hA.continuous.fst
    hm (fun _ ↦ norm_one)
  let : (uniformity W).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace W := UniformSpace.pseudoMetricSpace W
  have : UniformContinuousConstSMul ℂ W :=
    ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ W).uniformContinuous⟩
  exact extension_of_elementary T hel

end BMSZ.Theory.LeviExtension
