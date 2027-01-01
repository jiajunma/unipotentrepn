import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesProbeCoordinate
import CombUnipotent.Annihilator.SeriesProbeRows

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable {τ Λ Δ β : Type}

/-- An independent residual coordinate isolates the residual parameter. -/
theorem probe_unscaled (χ : β → τ → ℂ)
    (hi : LinearIndependent ℂ χ) (b : β) :
    ∃ g : (τ → ℂ) →ₗ[ℂ] ℂ, g (χ b) = 1 ∧ ∀ j, j ≠ b → g (χ j) = 0 := by
  obtain ⟨g, hg⟩ := probe_coordinate χ hi b
  refine ⟨g, ?_, ?_⟩
  · simpa using hg b
  · intro j hj
    simpa [hj] using hg j

end BMSZ.Counting.Continuation.AV.Packet
