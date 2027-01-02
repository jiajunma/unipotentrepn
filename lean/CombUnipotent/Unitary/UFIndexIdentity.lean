import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Classical Topology InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The two frequency errors cancel at the quotient. -/
theorem rayleigh_sequence_identity (D : V →ₗ[ℝ] V) (I : V →ₗᵢ[ℝ] V) (x z v : V) (α : ℝ) (β : ℝ) (hα : 0 < α) :
    D x - (β / α) • I x = D x - I z + I (z - β • v) - (β / α) • I (x - α • v) := by
  simp only [map_sub, map_smul, smul_sub, smul_smul]
  rw [div_mul_cancel₀ β hα.ne']
  abel

end BMSZ.Theory.Paper.JAMS
