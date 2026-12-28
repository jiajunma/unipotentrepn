import CombUnipotent.Analysis.OpenCellInductionElementary
import CombUnipotent.Analysis.OpenCellCompactMatrixData

/-! # Continuity of the diagonal action on the elementary inducing sections -/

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

variable [IsUniformAddGroup E] [PolynormableSpace ℂ F] [CompleteSpace F]
  [FirstCountableTopology F] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y₀ I : Type*} [TopologicalSpace X] [TopologicalSpace Y₀] [T2Space Y₀]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group X] [T2Space H]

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

set_option maxHeartbeats 1200000 in
theorem elementary
    (hB : IsProperMap (graph B))
    (he : Continuous η) (hf : IsCompact (η.ker : Set S))
    (hi : Continuous ι) (hpr : Continuous pr)
    (hχ : Continuous χ) (hρ : ∀ x, Continuous (fun g ↦ ρ g x))
    (hL : ∀ f, Continuous fun b ↦ M.L b f) : M.PureContinuous := by
  have := Packing.locallyCompact hB
  have hη := Gram.proper_small R.cosets hpr he hf
  have hθ := Y.polynomial R.modulus
  obtain ⟨ev,hv⟩ := R.source.points hB hη hθ R.character
  refine Model.elementary_orbits R.tests R.topology R.support R.left hi ?_ hχ hρ
  intro f
  refine ((ev 1).continuous.comp (hL f)).congr fun y ↦ ?_
  change ev 1 (M.L y f) = _
  rw [hv,M.rightF,R.right,one_mul]

end MatrixData
end Compact
end BMSZ.Analysis.OpenCell
