import CombUnipotent.Analysis.OpenCellCompactTranspose

/-! # The compact source on the induced side -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
variable {H U V K Q : Type*} [Group H] [Group K]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  [PolynormableSpace ℂ U] [FirstCountableTopology U] [CompleteSpace U]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [CompleteSpace V]
  [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : K →* H} {dk : Measure K} [IsFiniteMeasure dk] [dk.IsInvInvariant]
  {π : H →* (U →L[ℂ] U)} {σ : H → V →L[ℂ] V} {B : Pairing U V}
  {P : Set (ℝ → K)} {Z : Set (ℝ → H)}
  {j : V →L[ℂ] Q} {v : U →L⋆[ℂ] Q}

theorem dual_source (s : Small dk i π σ B P Z j v)
    (hp : ∀ u, Continuous fun k ↦ π (i k) u) :
    CompactSource dk i σ π B.flip := by
  exact ⟨CompactPair.of_complete (flip_paired s.paired) hp
    (fun u ↦ by rw [map_one,map_one]; rfl),
    admissible_opposite s.paired s.admissible (accepts_compact s.continuous),s.inverse⟩

end Compact
end BMSZ.Analysis.OpenCell
