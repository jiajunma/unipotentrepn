import CombUnipotent.Unitary.UFOrbitFixed
import CombUnipotent.Unitary.UFOrbitUnique
import CombUnipotent.Unitary.UFOrbitConvex
import CombUnipotent.Unitary.UFOrbitStable
import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The least norm vector is fixed by the group. -/
theorem realOrbitHull_minimum_fixed (U : K →* (V ≃ₗᵢ[ℝ] V)) (x : V) (v : V) (hm : v ∈ realOrbitHull U x) (hv : ‖(0 : V) - v‖ = ⨅ w : (realOrbitHull U x), ‖(0 : V) - (w : V)‖) : v ∈ realFixedSpace U := by
  apply (realFixedSpace_mem U v).mpr
  intro k
  exact real_minimum_unique (realOrbitHull U x) (realOrbitHull_convex U x) v hm hv
    (U k v) (realOrbitHull_stable U x k v hm) ((U k).norm_map v)

end BMSZ.Theory.Paper.JAMS
