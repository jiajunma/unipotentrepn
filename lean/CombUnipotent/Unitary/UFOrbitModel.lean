import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The closed real convex hull of one group orbit. -/
def realOrbitHull (U : K →* (V ≃ₗᵢ[ℝ] V)) (x : V) : Set V :=
  closure (convexHull ℝ (Set.range fun k => U k x))

/-- The real subspace fixed by all the isometries. -/
def realFixedSpace (U : K →* (V ≃ₗᵢ[ℝ] V)) : Submodule ℝ V :=
  ⨅ k : K, LinearMap.ker ((U k).toLinearEquiv.toLinearMap - LinearMap.id)

end BMSZ.Theory.Paper.JAMS
