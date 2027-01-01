import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- Continuous linear evaluation carries the derivative limit. -/
theorem sectionJet_map {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] (T : V →L[ℂ] Z) (f : ℝ → V) (v u : V) (h : sectionJet f v u) : sectionJet (fun t => T (f t)) (T v) (T u) := by
  have heq : sectionSlope (fun t => T (f t)) (T v) =
      T ∘ sectionSlope f v := by
    funext t
    change (t : ℂ)⁻¹ • (T (f t) - T v) =
      T ((t : ℂ)⁻¹ • (f t - v))
    rw [map_smul, map_sub]
  unfold sectionJet at h ⊢
  rw [heq]
  exact (T.continuous.tendsto u).comp h

end BMSZ.Theory.LeviExtension
