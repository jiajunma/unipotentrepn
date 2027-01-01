import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayProjection
import CombUnipotent.Annihilator.SeriesProbeFamily
import CombUnipotent.Annihilator.SeriesRayValues

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]
variable {n : ℕ}

/-- Independence of the leading rows from the two label tests. -/
theorem ray_row
    (r : Λ → β)
    (χ : β → τ → ℂ)
    (u : Λ → Finset κ)
    (F : Λ → κ → Finset ι)
    (w : Λ → κ → ℂ)
    (p : Λ → Δ)
    (A : Λ → Finset ι)
    (hd : ∀ i j, p i = p j → r i = r j → i = j)
    (hs : ∀ i j k, k ∈ u j → A i = F j k → p i = p j)
    (hn : ∀ i, probeWeight (A i) (u i) (F i) (w i) ≠ 0)
    (hi : LinearIndependent ℂ χ) :
    LinearIndependent ℂ (topRow r χ u F w) := by
  refine probe_family (V := ((τ × (ι → Bool)) → ℂ)) (topRow r χ u F w) r χ
    (fun t s ↦ LinearMap.proj (R := ℂ) (t, s)) u F w ?_ p A hd hs hn hi
  intro i t s
  exact ray_projection r χ u F w i t s

end BMSZ.Counting.Continuation.AV.Packet
