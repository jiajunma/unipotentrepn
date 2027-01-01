import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The residual product projects to the identity. -/
theorem polar_matrix_residual (θ : G ≃ₜ* G) (R : G →* Matrix ι ι ℂ) (hθ : ∀ x : G, R (θ x) * (R x)ᴴ = 1) (s : G) (hs : (R s)ᴴ = R s) : R (θ s * s) = 1 := by
  have h := hθ s
  rw [hs] at h
  rw [map_mul]
  exact h

end BMSZ.Theory.LeviExtension
