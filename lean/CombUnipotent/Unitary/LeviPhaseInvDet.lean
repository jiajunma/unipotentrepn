import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- Taking the opposite block inverts the determinant. -/
theorem levi_inv_det (h : (Outer m)ˣ) : (h⁻¹).val.det = (h.val.det)⁻¹ := by
  simpa only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_inv_eq_inv_val] using
    congrArg Units.val (map_inv Matrix.GeneralLinearGroup.det h)

end BMSZ.TypeA.Induction.Hermitian
