import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseTotal

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The phase equation cancels exactly the outer factor. -/
theorem levi_cancelled (hg : g.1 = true) (h : (Outer m)ˣ) (v : (Sq g)ˣ) (z : ℂˣ) :
    (z * correction m g.1 h).val ^ 2 = (diagonal (g := g) h v).det ↔ z.val ^ 2 = v.val.det := by
  rw [levi_total hg h v, Units.val_mul, mul_pow]
  have hc : (correction m g.1 h).val ≠ 0 := Units.ne_zero _
  constructor
  · exact fun h' => mul_right_cancel₀ (pow_ne_zero 2 hc) h'
  · intro h'
    rw [h']

end BMSZ.TypeA.Induction.Hermitian
