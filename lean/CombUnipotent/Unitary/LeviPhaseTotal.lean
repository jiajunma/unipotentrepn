import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseCovered
import CombUnipotent.Unitary.LeviPhaseRatio

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The determinant in covered coordinates. -/
theorem levi_total (hg : g.1 = true) (h : (Outer m)ˣ) (v : (Sq g)ˣ) : (diagonal (g := g) h v).det = v.val.det * (correction m g.1 h).val ^ 2 := by
  rw [levi_ratio h v, levi_covered hg h]

end BMSZ.TypeA.Induction.Hermitian
