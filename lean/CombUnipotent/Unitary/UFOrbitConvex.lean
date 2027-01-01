import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The closed orbit hull is real convex. -/
theorem realOrbitHull_convex (U : K →* (V ≃ₗᵢ[ℝ] V)) (x : V) : Convex ℝ (realOrbitHull U x) := by
  rw [realOrbitHull]
  exact (convex_convexHull ℝ (Set.range fun k => U k x)).closure

end BMSZ.Theory.Paper.JAMS
