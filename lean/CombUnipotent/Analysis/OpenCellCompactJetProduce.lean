import CombUnipotent.Analysis.OpenCellCompactJetSection

/-! # Compact derivative seminorms from scalar section tests -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure Derivative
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

variable [MeasurableSpace G] [MeasurableMul G] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W] [T2Space E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ F] [CompleteSpace F] [CompleteSpace E]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology W]
  [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  [IsTopologicalGroup G]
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


local instance : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype
variable {P₀ : Set (ℝ → X)} {P₁ : Set (ℝ → H)} {P₂ : Set (ℝ → G)}


namespace MatrixData
variable (R : MatrixData K Y ds θ q P L I₀ X₀ Z)
  {Z₁ : Set (ℝ → H)} [SecondCountableTopology X]
include R

set_option maxHeartbeats 1400000 in
theorem compact_jets (μ : Measure G) [μ.IsMulLeftInvariant] [SigmaFinite μ]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hA : IsProperMap (graph A)) (hB : IsProperMap (graph B))
    (he : Continuous η) (hf : IsCompact (η.ker : Set S))
    (hi : Continuous ι) (hk : Continuous κ) (hpr : Continuous pr)
    (hχ : ∀ g, χ g * χ g = 1) (hδ : ∀ w, Continuous (fun g ↦ M.δ g w))
    (C : Frame ι η κ P₀ P₁ P₂) (hρ : WeakOn ρ P₂)
    (ht : R.Differential P₁) (hs : P₁ ⊆ Z₁) (hp : ∀ p ∈ P₀, κ ∘ p ∈ Z₁)
    (hσ : Regular κ Z₁ M.L) : Jets (K.ev 1) (M.target.comp κ) P₀ := by
  have := Packing.locallyCompact hB
  obtain ⟨d,s,_⟩ := R.produce (μ := μ) hA hB he hf hi hk hpr hχ hδ
  have h : Regular κ Z₁ M.target := hσ.quotient s.open_surjective.2 d.equivariant
  exact R.jets d s.open_surjective.2 hA hB.continuous hi hk
    (Gram.proper_small R.cosets hpr he hf) hχ C hρ
    (fun p hP x l ↦ (h.smooth p (hs hP) x l).of_le (by simp))
    (fun p hP x l ↦ (h.smooth _ (hp p hP) x l).of_le (by simp)) ht

end MatrixData

end Compact
end BMSZ.Analysis.OpenCell
