import CombUnipotent.LeviExtension.InducedRadicalBoth
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Real linear extraction of the skew part for the given adjoint. -/
def leviHalfSkew (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) :
    Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ :=
  (2 : ℝ)⁻¹ • (LinearMap.id - s)

end BMSZ.Theory.LeviExtension
