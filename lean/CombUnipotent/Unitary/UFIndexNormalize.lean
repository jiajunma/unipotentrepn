import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Normalization multiplies the entire residual by the reciprocal norm. -/
theorem rayleigh_sequence_normalize (D : V →ₗ[ℝ] V) (I : V →ₗᵢ[ℝ] V) (x : V) (γ : ℝ) : D (rayleighUnit x) - γ • I (rayleighUnit x) = ‖x‖⁻¹ • (D x - γ • I x) := by
  unfold rayleighUnit
  rw [map_smul, map_smul, smul_sub, smul_comm γ ‖x‖⁻¹ (I x)]

end BMSZ.Theory.Paper.JAMS
