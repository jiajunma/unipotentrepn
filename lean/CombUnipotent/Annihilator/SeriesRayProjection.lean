import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayValues

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]
variable {n : ℕ}

/-- The sign identity holds on the leading row by evaluation. -/
theorem ray_projection
    (r : Λ → β)
    (χ : β → τ → ℂ)
    (u : Λ → Finset κ)
    (F : Λ → κ → Finset ι)
    (w : Λ → κ → ℂ)
    (i : Λ) (t : τ) (s : ι → Bool) :
    (LinearMap.proj (R := ℂ) (t, s)) (topRow r χ u F w i) =
      χ (r i) t * (∑ k ∈ u i, w i k * cubeWord (F i k) s) := by rfl

end BMSZ.Counting.Continuation.AV.Packet
