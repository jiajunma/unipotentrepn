import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The unit phase is the normalized complex scalar. -/
theorem levi_value : (unitPhase z).val = z.val / (‖z.val‖ : ℂ) := by
  simp only [unitPhase, MonoidHom.div_apply, Units.val_div_eq_div_val, MonoidHom.id_apply] <;> rfl

end BMSZ.TypeA.Induction.Hermitian
