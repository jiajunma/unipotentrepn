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

/-- Squaring the phase compares a complex number with its conjugate. -/
theorem levi_phase_square : (unitPhase z).val ^ 2 = z.val / conj z.val := by
  rw [levi_value (z := z), div_pow, ← Complex.mul_conj' z.val]
  have hz : z.val ≠ 0 := z.ne_zero
  have hcz : conj z.val ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
  field_simp [hz, hcz] <;> ring

end BMSZ.TypeA.Induction.Hermitian
