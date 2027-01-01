import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A peak function built from squared norms of sums over the specified family. -/
def unitaryPeak [Fintype ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (v : ι → V) (k : K) : ℝ :=
  (∑ i : ι, ‖v i + D k (v i)‖ ^ 2) / (4 * (Fintype.card ι : ℝ))

end BMSZ.Theory.Paper.JAMS
