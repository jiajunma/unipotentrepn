import CombUnipotent.Unitary.UFOrbitFixed
import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The fixed space is closed. -/
theorem realFixedSpace_closed (U : K →* (V ≃ₗᵢ[ℝ] V)) : IsClosed (realFixedSpace U : Set V) := by
  have h : (realFixedSpace U : Set V) = ⋂ k : K, {z : V | U k z = z} := by
    ext z
    rw [Set.mem_iInter]
    exact realFixedSpace_mem U z
  rw [h]
  exact isClosed_iInter fun k => isClosed_eq (U k).toContinuousLinearEquiv.continuous continuous_id

end BMSZ.Theory.Paper.JAMS
