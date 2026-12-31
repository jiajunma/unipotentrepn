import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The product determinant in a Witt basis. -/
theorem levi_diagonal (h : (Outer m)ˣ) (v : (Sq g)ˣ) : (diagonal (g := g) h v).det = h.val.det * (v.val.det * conj ((h⁻¹).val.det)) := by
  unfold diagonal
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_conjTranspose]
  rfl

end BMSZ.TypeA.Induction.Hermitian
