import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesLimitIndependent
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- Linear evaluations reflect independence of the tested columns. -/
theorem ray_pull
    (X : Λ → V)
    (T : τ → V →ₗ[ℂ] ℂ)
    (h : LinearIndependent ℂ (fun i (t : τ) ↦ T t (X i))) :
    LinearIndependent ℂ X := by
  exact LinearIndependent.of_comp (LinearMap.pi T) h

end BMSZ.Counting.Continuation.AV.Packet
