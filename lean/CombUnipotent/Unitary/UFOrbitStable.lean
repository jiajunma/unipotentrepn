import CombUnipotent.Unitary.UFOrbitOrbit
import CombUnipotent.Unitary.UFOrbitContinuous
import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The closed orbit hull is stable under each group element. -/
theorem realOrbitHull_stable (U : K →* (V ≃ₗᵢ[ℝ] V)) (x : V) (g : K) (v : V) (hv : v ∈ realOrbitHull U x) : U g v ∈ realOrbitHull U x := by
  unfold realOrbitHull at hv ⊢
  have h := closed_hull_image (Set.range fun k => U k x)
    (U g).toContinuousLinearEquiv.toContinuousLinearMap v hv
  exact closure_mono (convexHull_mono (real_orbit_map U x g)) h

end BMSZ.Theory.Paper.JAMS
