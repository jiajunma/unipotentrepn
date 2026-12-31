import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseIdentity

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The identity maps to the identity in all three coordinates. -/
theorem levi_one (m : ℕ) (g : GroupLabel) : assemble m g 1 = 1 := by
  change (1, 1, 1 * correction m g.1 1) = (1, 1, 1)
  rw [levi_identity, mul_one]

end BMSZ.TypeA.Induction.Hermitian
