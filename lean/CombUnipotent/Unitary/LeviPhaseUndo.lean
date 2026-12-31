import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseCoordinates

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- Divide out only the outer phase to recover residual membership. -/
theorem levi_undo (h : (Outer m)ˣ) (v : (Sq g)ˣ) (z : ℂˣ) : InLevi m g (h, v, z) ↔ (v, z / correction m g.1 h) ∈ group g := by
  simpa only [div_mul_cancel] using
    (levi_coordinates h v (z / correction m g.1 h))

end BMSZ.TypeA.Induction.Hermitian
