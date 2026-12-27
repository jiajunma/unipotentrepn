import CombUnipotent.Analysis.OpenCellCompactExtensionTransverse

/-! # Derivatives of scalar Schwartz sections in an ambient matrix frame -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Extension
variable {K : Type*} [Group K] {i : K →* J} {c : P →* ℂ}
variable [TopologicalSpace K] [CompactSpace K] [TopologicalSpace J] [IsTopologicalGroup J]
  [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace H]
  [IsTopologicalGroup H] [IsTopologicalGroup G]
  {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace K]
  {p : J → Ω} {δ : J → ℝ≥0} {dk : Measure K}
variable [TopologicalSpace S] [IsTopologicalGroup S] [MeasurableSpace S]
  [OpensMeasurableSpace S] [MeasurableMul S] [FirstCountableTopology H]
  {ds : Measure S} [ds.IsMulLeftInvariant] [SFinite ds] [IsFiniteMeasureOnCompacts ds]
  {θ : S → ℂ} {F : Type*} {Y₀ : Set (ℝ → K)}
variable [IsTopologicalGroup K] [T2Space K] [BaireSpace J] [T2Space J] [SigmaCompactSpace P]
  [T2Space G] [T2Space H] [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
  [SecondCountableTopology H]
  {E V W : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [FirstCountableTopology F] [CompleteSpace F] [ContinuousSMul ℂ F] [T2Space F]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [FirstCountableTopology V] [CompleteSpace V] [ContinuousSMul ℂ V]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {l : V →L[ℂ] C(K,ℂ)} {f' : V → H → ℂ}
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}
  {Q₀ : Picture M X}
  {I J₀ I₀ X₀ Y₁ U' : Type*}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₁] [T2Space Y₁]
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] {r₀ : J₀ → U' → H}
  {V₀ Z₁ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  {pr : H → Y₁} {C : Bundle pr I V₀}
  {F₀ : Type*} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]


variable [PolynormableSpace ℂ F]

omit [TopologicalSpace G] [CompactSpace X] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology H] [CompactSpace X₀] in
theorem from_product {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    {u : N → H} {Z' : Set (ℝ → H)} (D' : Product Z' u) (S' : MatrixFrame B u)
    (R : MatrixData Q₀ Y ds θ r₀ C F₀ I₀ X₀ Z₁)
    (hB : IsProperMap (graph B))
    (hη : Continuous η) (hf : IsCompact (η.ker : Set S)) (hpr : Continuous pr)
    (hw : ∀ d ∈ Z', Closure.Smooth (M.L ∘ d)) : Derived B M.value := by
  have := Packing.locallyCompact hB
  have hr := Gram.proper_small R.cosets hpr hη hf
  have hp := Y.polynomial R.modulus
  obtain ⟨ev,hev⟩ := R.source.points hB hr hp R.character
  refine D'.derived S' hB.continuous.fst ?_ hev ?_ hw
  · intro x
    obtain ⟨u,hu,hd,e⟩ := R.source.induced x
    rw [funext e]
    exact average_continuous (Y := Y) hB hr hp R.character hd hu
  · intro k y z
    rw [M.rightF,R.right]

end Extension
end Compact
end BMSZ.Analysis.OpenCell
