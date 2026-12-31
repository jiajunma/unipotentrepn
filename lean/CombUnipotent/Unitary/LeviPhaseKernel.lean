import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseIdentity
import CombUnipotent.Unitary.LeviPhaseUndo

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The inverse image over both identity matrices detects exactly the residual sheet. -/
theorem levi_kernel (m : ℕ) (g : GroupLabel) (z : ℂˣ) : InLevi m g (1, 1, z) ↔ (1, z) ∈ group g := by
  simpa [levi_identity] using
    (levi_undo (m := m) (g := g) (1 : (Outer m)ˣ) (1 : (Sq g)ˣ) z)

end BMSZ.TypeA.Induction.Hermitian
