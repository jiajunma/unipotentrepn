import CombUnipotent.LeviExtension.InducedPolarMatrix
import CombUnipotent.LeviExtension.InducedPolarCompact
import CombUnipotent.LeviExtension.InducedPolarAutomorphism
import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Self-adjoint factors with a compact covering kernel. -/
theorem polar_matrix_kernel_character (μ : Measure G) [μ.IsHaarMeasure] (θ : G ≃ₜ* G) (L : Subgroup G) [CompactSpace L] (R : G →* Matrix ι ι ℂ) (hθ : ∀ x : G, R (θ x) * (R x)ᴴ = 1) (hL : ∀ x : G, R x = 1 → x ∈ L) (s : G) (hs : (R s)ᴴ = R s) : modularCharacter s = 1 := by
  apply polar_factor_character μ θ s
  exact polar_compact_factor μ L
    ⟨θ s * s, hL _ (polar_matrix_residual θ R hθ s hs)⟩

end BMSZ.Theory.LeviExtension
