import CombUnipotent.Analysis.OpenCellCompactOrbitConull

/-! # Open-orbit data from matrix geometry and the ordinary flag Jacobian -/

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
  [dk.IsOpenPosMeasure] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
  [TopologicalSpace L] [CompactSpace L] [TopologicalSpace H]
  [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [SigmaCompactSpace G] [WeaklyLocallyCompactSpace G]
  [IsTopologicalGroup J]
  {F V : Type*}
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {l : F →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}
  {f : F → H → ℂ} {v : V → H → ℂ}

theorem open_orbit
    (C : Stabilizers Y i₁ j₁) (hi : Continuous i₁)
    (ha : Continuous a) (hb : Continuous b) (hj : Continuous j)
    (W : Forms Y T I) (he : W.Extends) (hT : Continuous T) (hc : Components i T)
    {s : ℝ} (hδ : ∀ t ∈ P, (δ t : ℝ) = |LinearMap.det (planeEnd Y T t)| ^ s)
    (F₁ : Values P i b l f) (F₂ : Values P i b r v)
    (hp : ∀ t ∈ P, F₁.scalar t * F₂.scalar t = (δ t : ℂ))
    (ν : Measure X) (μ : Measure G)
    [ν.IsInvInvariant] [μ.IsInvInvariant] [ν.IsMulLeftInvariant] [μ.IsMulLeftInvariant]
    [IsFiniteMeasure ν] [SigmaFinite μ] [IsFiniteMeasureOnCompacts μ]
    [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧
      Nonempty (OpenOrbit Ω dk (c • ν) μ l r (restrict m j f) (restrict m j v)) := by
  have hD := double_of_modulus M hδ
  exact F₁.construct F₂ R hp hD ha hb hj (M.compact C hi)
    (open_cell R M W he hT hD) (conull R M W he hT hc hD) ν μ

end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
