import CombUnipotent.LeviExtension.InducedPolarMatrix
import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A faithful representation detects an inverted factor. -/
theorem polar_matrix_inverted (θ : G ≃ₜ* G) (R : G →* Matrix ι ι ℂ) (hθ : ∀ x : G, R (θ x) * (R x)ᴴ = 1) (hi : Function.Injective R) (s : G) (hs : (R s)ᴴ = R s) : s ∈ invertedFactors θ := by
  have hmul : θ s * s = 1 := by
    apply hi
    rw [map_one]
    exact polar_matrix_residual θ R hθ s hs
  change θ s = s⁻¹
  exact eq_inv_of_mul_eq_one_left hmul

end BMSZ.Theory.LeviExtension
