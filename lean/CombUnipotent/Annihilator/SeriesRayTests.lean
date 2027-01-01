import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesLimitIndependent
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- Independence of the limit implies independence on the whole test family. -/
theorem ray_tests [Fintype Λ]
    (X : Λ → V)
    (Y : Λ → τ → ℂ)
    (T : τ → ℝ → V →ₗ[ℂ] ℂ)
    (hT : ∀ i t, Tendsto (fun r ↦ T t r (X i)) atTop (𝓝 (Y i t)))
    (hY : LinearIndependent ℂ Y) :
    LinearIndependent ℂ (fun i (z : τ × ℝ) ↦ T z.1 z.2 (X i)) := by
  refine limit_independent (atTop : Filter ℝ)
    (fun i (z : τ × ℝ) ↦ T z.1 z.2 (X i)) Y ?_ hY
  intro t
  refine ⟨fun r ↦ (t, r), ?_⟩
  intro i
  exact hT i t

end BMSZ.Counting.Continuation.AV.Packet
