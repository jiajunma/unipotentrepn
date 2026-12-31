import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The three-block map preserves the group law. -/
theorem levi_multiply (x : (Outer m)ˣ × group g) (y : (Outer m)ˣ × group g) :
    assemble m g (x * y) = assemble m g x * assemble m g y := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · change (x.2.val.2 * y.2.val.2) * correction m g.1 (x.1 * y.1) =
        (x.2.val.2 * correction m g.1 x.1) * (y.2.val.2 * correction m g.1 y.1)
      rw [map_mul]
      exact mul_mul_mul_comm _ _ _ _

end BMSZ.TypeA.Induction.Hermitian
