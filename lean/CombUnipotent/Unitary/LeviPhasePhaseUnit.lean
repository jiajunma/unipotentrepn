import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseValue

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- On the compact outer block the phase retains the determinant itself. -/
theorem levi_phase_unit (h : ‖z.val‖ = 1) : unitPhase z = z := by
  apply Units.ext
  rw [levi_value (z := z), h]
  simp

end BMSZ.TypeA.Induction.Hermitian
