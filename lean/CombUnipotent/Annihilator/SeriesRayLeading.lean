import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- Only the selected exponents require a sign formula. -/
theorem ray_leading
    (a : ι → ℝ)
    (u : Finset κ)
    (x : κ → ι → ℝ)
    (w : κ → ℂ)
    (F : κ → Finset ι)
    (s : ι → Bool)
    (c : κ → (ι → Bool) → ℂ)
    (h : ∀ k ∈ u, x k = a → c k s = w k * cubeWord (F k) s) :
    (∑ k ∈ (u.filter (fun k ↦ x k = a)), c k s) =
      (∑ k ∈ (u.filter (fun k ↦ x k = a)), w k * cubeWord (F k) s) := by
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hku, hxa⟩ := Finset.mem_filter.mp hk
  exact h k hku hxa

end BMSZ.Counting.Continuation.AV.Packet
