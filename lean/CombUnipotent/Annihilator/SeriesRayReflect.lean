import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayTests
import CombUnipotent.Annihilator.SeriesRayPull
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- Linear tests tending to independent functions separate the original classes. -/
theorem ray_reflect
    [Fintype Λ]
    (X : Λ → V)
    (Y : Λ → τ → ℂ)
    (T : τ → ℝ → V →ₗ[ℂ] ℂ)
    (hT : ∀ i t, Tendsto (fun r ↦ T t r (X i)) atTop (𝓝 (Y i t)))
    (hY : LinearIndependent ℂ Y) :
    LinearIndependent ℂ X := by
  exact ray_pull X (fun z : τ × ℝ ↦ T z.1 z.2) (ray_tests X Y T hT hY)

end BMSZ.Counting.Continuation.AV.Packet
