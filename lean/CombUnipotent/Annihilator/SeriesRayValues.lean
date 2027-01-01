import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesProbeRows

/-! # The leading row of a tested real trace -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open scoped Classical

variable {ι κ τ Λ β : Type}

/-- Assignments whose doubled exponent is the whole chosen vector. -/
def topAssignments [Fintype ι] (a : ι → ℝ) (u : Λ → Finset κ) (x : Λ → κ → ι → ℝ)
    (i : Λ) : Finset κ :=
  (u i).filter (fun k ↦ x i k = a)

/-- The residual test multiplied by the sign polynomial of the selected terms. -/
def topRow (r : Λ → β) (χ : β → τ → ℂ) (u : Λ → Finset κ)
    (F : Λ → κ → Finset ι) (w : Λ → κ → ℂ) (i : Λ) (z : τ × (ι → Bool)) : ℂ :=
  χ (r i) z.1 * (∑ k ∈ u i, w i k * cubeWord (F i k) z.2)

end BMSZ.Counting.Continuation.AV.Packet
