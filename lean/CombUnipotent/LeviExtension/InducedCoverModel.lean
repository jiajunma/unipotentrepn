import CombUnipotent.LeviExtension.InducedGradeIdentity
import CombUnipotent.LeviExtension.InducedGradeScale
import Mathlib.Algebra.Group.Conj
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Convex.PathConnected

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- Raise a chosen lift of the scaled coordinates to the given kernel exponent. -/
def radicalPower (s : E → H) (d : ℕ) (x : E) : H :=
  (s ((d : ℝ)⁻¹ • x)) ^ d

end BMSZ.Theory.LeviExtension
