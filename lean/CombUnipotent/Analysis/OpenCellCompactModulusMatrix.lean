import CombUnipotent.Analysis.OpenCellCompactModulusFlag

/-! # The small subgroup modulus in (7.16) -/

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
namespace Diagonal
variable {I : Type*}
variable {K Ω : Type*} [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
  (R : OrbitModel P p i δ dk) (M : Diagonal Y P T a b)
include R M
variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [BorelSpace K] [SecondCountableTopology K] [IsFiniteMeasure dk] [dk.IsMulLeftInvariant]
  [NeZero dk] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [WeaklyLocallyCompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

theorem restriction_7_16
    (C : Stabilizers Y i₁ j₁) (hk : ∀ g, (∀ u, A g u = u) → ∃ s, m g = η s)
    (hb : Continuous b) (hη : Continuous η) (hf : IsCompact (η.ker : Set S))
    (W : Forms Y T I) (he : W.Extends) (hT : Continuous T) (hc : Components i T)
    {d : ℝ} (hδ : ∀ t ∈ P, (δ t : ℝ) = |LinearMap.det (planeEnd Y T t)| ^ d)
    (ds : Measure S) [ds.IsHaarMeasure] (dh : Measure H)
    [dh.IsHaarMeasure] [dh.IsMulRightInvariant] (s : S) (F : S → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ t, F (t*s) ∂ds) = (δ (b (η s)) : ℝ≥0∞) * ∫⁻ t, F t ∂ds ∧
      (δ (b (η s)) : ℝ) = |(Gram.restriction Y.l (B (η s))).det| ^ d := by
  have hD := double_of_modulus M hδ
  have hu : ∀ᵐ k ∂dk, p (i k) ∈ Set.range (p ∘ b) := by
    rw [← range_eq R M hD]
    filter_upwards [conull R M W he hT hc hD] with k hk
    obtain ⟨z,hz⟩ := hk
    exact ⟨z,hz.symm⟩
  exact ⟨R.modulus (M.stabilizer C hk) hu hb hη hf ds dh s F hF,
    by rw [hδ _ (M.small _),M.small_det]⟩

end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
