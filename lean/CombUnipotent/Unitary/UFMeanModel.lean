import CombUnipotent.Unitary.UFFixedModel
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Bound on the residual of a pair consisting of mass and weighted value. -/
def compactResidual (p : V → ℝ) (u : V) (C E : ℝ) : Set (ℝ × V) :=
  {x | p (x.2 - x.1 • u) ≤ x.1 * C + E}

/-- A simultaneous convex approximation to the mass and the weighted vector. -/
def compactMean (t : K → ℝ) (x : K → V) (c : ℝ) (y : V) : Prop :=
  (c, c • y) ∈ closure (convexHull ℝ (Set.range fun k => (t k, t k • x k)))

end BMSZ.Theory.Paper.JAMS
