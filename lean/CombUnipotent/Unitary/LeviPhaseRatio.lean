import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseDiagonal
import CombUnipotent.Unitary.LeviPhaseInvDet
import CombUnipotent.Unitary.LeviPhasePhaseSquare

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The determinant of the full action equals the residual determinant times the phase square. -/
theorem levi_ratio (h : (Outer m)ˣ) (v : (Sq g)ˣ) :
    (diagonal (g := g) h v).det = v.val.det * (unitPhase (Matrix.GeneralLinearGroup.det h)).val ^ 2 := by
  rw [levi_diagonal h v, levi_inv_det h,
    levi_phase_square (z := Matrix.GeneralLinearGroup.det h)]
  change h.val.det * (v.val.det * conj ((h.val.det)⁻¹)) =
    v.val.det * (h.val.det / conj h.val.det)
  rw [map_inv₀, div_eq_mul_inv]
  ring

end BMSZ.TypeA.Induction.Hermitian
