import CombUnipotent.Unitary.UFOrbitSelf
import CombUnipotent.Unitary.UFOrbitConvex
import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Existence of a vector of least norm in the closed orbit hull. -/
theorem realOrbitHull_minimum [CompleteSpace V] (U : K →* (V ≃ₗᵢ[ℝ] V)) (x : V) : ∃ v ∈ realOrbitHull U x, ‖(0 : V) - v‖ = ⨅ w : (realOrbitHull U x), ‖(0 : V) - (w : V)‖ := by
  have hne : (realOrbitHull U x).Nonempty := ⟨x, realOrbitHull_self U x⟩
  have hclosed : IsClosed (realOrbitHull U x) := isClosed_closure
  exact exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete
    (realOrbitHull_convex U x) (0 : V)

end BMSZ.Theory.Paper.JAMS
