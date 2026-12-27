import CombUnipotent.Analysis.OpenCellCompactMatrixData

/-! # Constructing the average, dense evaluation and full image together -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
variable {G H E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}

variable {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {S : Type*} [Group S] {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {I₀ X₀ : Type*} [TopologicalSpace X₀] [CompactSpace X₀]
  {Z : Type} [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace S]
  [IsTopologicalGroup S] [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] {ds : Measure S} [ds.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts ds] [SFinite ds] {θ : S → ℂ}

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W] [T2Space E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ F] [CompleteSpace F] [CompleteSpace E]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology W]
  [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  [IsTopologicalGroup G]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {X Y₀ I : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y₀] [T2Space Y₀]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable [Group X] [IsTopologicalGroup X] [ds.IsOpenPosMeasure] [T2Space H]
  [FiniteDimensional ℝ U]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J₀ : Type*} {q : J₀ → T → H} {κ : X →* H}

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  [ContinuousSMul ℂ L] [CompleteSpace L] [FirstCountableTopology L] [T2Space F]

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀]
  [FiniteDimensional ℝ Z₀]

variable [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
  {Q₀ : Gram.Parabolic ι η κ} {Y : Gram.Witt Q₀ A B Z₀}
  {K : Picture M X} {pr : H → Y₀} {P : Bundle pr I V}

namespace MatrixData
variable (R : MatrixData K Y ds θ q P L I₀ X₀ Z)
include R

set_option maxHeartbeats 1400000 in
theorem produce
    (hA : IsProperMap (graph A)) (hB : IsProperMap (graph B))
    (he : Continuous η) (hf : IsCompact (η.ker : Set S))
    (hi : Continuous ι) (hk : Continuous κ) (hpr : Continuous pr)
    (hχ : ∀ g, χ g * χ g = 1) (hδ : ∀ w, Continuous (fun g ↦ M.δ g w)) :
    ∃ d : Extension μ M, Saturated d P η θ ∧ DenseRange (K.ev 1) := by
  have := Packing.locallyCompact hB
  have hη := Gram.proper_small R.cosets hpr he hf
  have hι := Gram.proper_middle Y.blocks hA hB.continuous hi
  have hθ := Y.polynomial R.modulus
  obtain ⟨ev,hv⟩ := R.source.points hB hη hθ R.character
  have sep (f g) (h : ∀ y, ev y f = ev y g) : f = g :=
    R.source.separate (funext (fun y ↦ (hv y f).symm.trans ((h y).trans (hv y g))))
  have hin := (R.source.compactImage hv).contains R.cosets R.charts hB hη
  obtain ⟨T⟩ := rapid_of_induced (μ := μ) Y.blocks hB hη hθ R.character
    R.source.induced R.left ev hv R.tests R.support R.topology hι hA.continuous.fst
    R.moderate (quadratic_unitary _ hχ)
  let : (uniformity W).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace W := UniformSpace.pseudoMetricSpace W
  have : UniformContinuousConstSMul ℂ W :=
    ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ W).uniformContinuous⟩
  obtain ⟨d⟩ := extension_of_rapid T hδ
  refine ⟨d,saturated_of_extension d Y.blocks hB hι R.left ev hv sep pr hpr P R.cosets hin
    R.charts.lift hk Q₀.normalize Y.compact (Gram.short_adjoint Y.j)
    (fun u ↦ (Y.j.norm_map u).le) R.smooth R.equivariance Y.flag Q₀.factor,?_⟩
  change DenseRange (fun w : fixed M.δ ↦ M.fib.ev (K.base 1) w.val)
  rw [R.base,map_one]
  exact covered_dense d R.left hδ R.cosets hin hv hpr hi
    (localProper R.cosets hpr Y.blocks hA hB.continuous hi) R.compatible

end MatrixData
end Compact
end BMSZ.Analysis.OpenCell
