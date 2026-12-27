import CombUnipotent.Analysis.OpenCellCompactRestriction

/-! # Tests for both scalar principal series from the intermediate quotient -/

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
  {ι : G →* H} {η : S →* H} {I₀ X₀ : Type*} [TopologicalSpace X₀]
  {Z : Type} [TopologicalSpace H] [TopologicalSpace S]
  [MeasurableSpace S]
  [FiniteDimensional ℝ D] {ds : Measure S}
  {θ : S → ℂ}

variable {X Y₀ I : Type*} [TopologicalSpace X] [TopologicalSpace Y₀]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Group X]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J₀ : Type*} {q : J₀ → T → H} {κ : X →* H}

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [UniformSpace L]

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀]
  [FiniteDimensional ℝ Z₀]

variable {Q₀ : Gram.Parabolic ι η κ} {Y : Gram.Witt Q₀ A B Z₀}
  {K : Picture M X} {pr : H → Y₀} {P : Bundle pr I V}
variable [T2Space Y₀] [FiniteDimensional ℝ V] [T2Space H] [IsTopologicalGroup H]
  [IsTopologicalGroup S] [OpensMeasurableSpace S] [MeasurableMul S]
  [ds.IsMulLeftInvariant] [ds.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ds]
  [SFinite ds] [ContinuousSMul ℂ L] [FirstCountableTopology L] [CompleteSpace L]
  [IsUniformAddGroup L] [PolynormableSpace ℂ F] [T2Space F] [CompleteSpace F] [FirstCountableTopology F]
  {K₁ F' : Type*} [TopologicalSpace K₁] [MeasurableSpace K₁] [CompactSpace K₁]
  {dk : Measure K₁} [dk.IsOpenPosMeasure]
  [AddCommGroup F'] [Module ℂ F'] [TopologicalSpace F']
  {l : F' →L[ℂ] C(K₁,ℂ)} {a : F →L[ℂ] F'}
  {τ : H → F' →L[ℂ] F'}

namespace MatrixData
variable (R : MatrixData K Y ds θ q P L I₀ X₀ Z)
include R

theorem testsOn (hB : IsProperMap (graph B)) (hη : IsProperMap η)
    (hp : Continuous pr) (T : Restriction dk M.value a l P) :
    TestsOn dk a l := by
  obtain ⟨ev,hv⟩ := R.source.points hB hη (Y.polynomial R.modulus) R.character
  have hin := (R.source.compactImage hv).contains R.cosets R.charts hB hη
  have : SigmaCompactSpace H := by
    apply isSigmaCompact_univ_iff.mp
    let Z := (D →L[ℝ] D) × (D →L[ℝ] D)
    refine ⟨fun n ↦ graph B ⁻¹' compactCovering Z n,
      fun n ↦ hB.isCompact_preimage (isCompact_compactCovering Z n),?_⟩
    rw [← Set.preimage_iUnion,iUnion_compactCovering,Set.preimage_univ]
  have : SigmaCompactSpace Y₀ := by
    apply isSigmaCompact_univ_iff.mp
    simpa only [Set.image_univ,Set.range_eq_univ.mpr (projection_surjective P)] using
      (isSigmaCompact_univ.image hp)
  exact T.tests hv hin

end MatrixData
end Compact
end BMSZ.Analysis.OpenCell
