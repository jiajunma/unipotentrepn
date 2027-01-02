import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The unnormalized perturbation by a real linear operator. -/
def rayleighStep (D : V →ₗ[ℝ] V) (t : ℝ) (v : V) : V :=
  v + t • D v

/-- Real normalization, used below only with a positive norm. -/
def rayleighUnit (u : V) : V :=
  ‖u‖⁻¹ • u

/-- Center an operator at a real candidate eigenvalue. -/
def rayleighShift (T : V →ₗ[ℝ] V) (β : ℝ) : V →ₗ[ℝ] V :=
  T - β • LinearMap.id

end BMSZ.Theory.Paper.JAMS
