import CombUnipotent.Analytic.UnitModel
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.MeanValue

/-! # Complex lines and the open charts on unit groups -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

variable {R S : Type*} [NormedRing R] [NormedRing S]

/-- Extend a homomorphism by zero off the open set of units.
Only its germ at the identity enters the derivative. -/
def unitExtension (φ : Rˣ →* Sˣ) (x : R) : S := by
  classical
  exact if h : IsUnit x then ↑(φ h.unit) else 0

variable [NormedAlgebra ℂ R] [NormedAlgebra ℂ S]

/-- The chart derivative using the open embeddings of the two unit groups. -/
def UnitDerivative (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S) : Prop :=
  HasFDerivAt (unitExtension φ) A 1

/-- Scalars at which a line through the identity leaves the open unit group. -/
def singularParameters (x : R) : Set ℂ := {z | ¬IsUnit (1 - z • x)}

/-- An exponential line mapped to the target algebra. -/
def unitCurve (φ : Rˣ →* Sˣ) [CompleteSpace R] (x : R) (t : ℂ) : S :=
  ↑(φ (unitExp (t • x)))

end BMSZ.Counting.Analytic
