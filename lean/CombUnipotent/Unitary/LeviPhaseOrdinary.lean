import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The ordinary correction is trivial. -/
theorem levi_ordinary (hg : g.1 = false) (h : (Outer m)ˣ) :
    correction m g.1 h = 1 := by simp [correction, hg]

end BMSZ.TypeA.Induction.Hermitian
