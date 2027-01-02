import CombUnipotent.Unitary.UFRayleighShift
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Centering does not change the commutator. -/
theorem rayleigh_shift_commutator (T : V →ₗ[ℝ] V) (β : ℝ) (S : V →ₗ[ℝ] V) (a : ℝ) (v : V) : rayleighShift S a ((rayleighShift T β) v) - (rayleighShift T β) (rayleighShift S a v) = S (T v) - T (S v) := by
  simp only [rayleigh_shift, map_sub, map_smul]
  module

end BMSZ.Theory.Paper.JAMS
