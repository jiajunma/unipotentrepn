import CombUnipotent.LeviExtension.InducedPolarKernel
import CombUnipotent.LeviExtension.InducedPolarCompact
import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Trivial character on the original covering group. -/
theorem polar_matrix_character (μ : Measure G) [μ.IsHaarMeasure] (θ : G ≃ₜ* G) (K : Subgroup G) [CompactSpace K] (L : Subgroup G) [CompactSpace L] (R : G →* Matrix ι ι ℂ) (hθ : ∀ x : G, R (θ x) * (R x)ᴴ = 1) (hL : ∀ x : G, R x = 1 → x ∈ L) (hp : ∀ x : G, ∃ s : G, ∃ k : K, x = s * (k : G) ∧ (R s)ᴴ = R s) (x : G) : modularCharacter x = 1 := by
  obtain ⟨s, k, hx, hs⟩ := hp x
  rw [hx, map_mul, polar_matrix_kernel_character μ θ L R hθ hL s hs,
    polar_compact_factor μ K k, mul_one]

end BMSZ.Theory.LeviExtension
