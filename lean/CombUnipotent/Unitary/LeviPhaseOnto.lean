import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseUndo

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- Every allowed sheet has a preimage, including the zero-dimensional residual group. -/
theorem levi_onto (x : (Outer m)ˣ × (Sq g)ˣ × ℂˣ) (hx : InLevi m g x) :
    ∃ y, assemble m g y = x := by
  rcases x with ⟨h, v, z⟩
  have hz : (v, z / correction m g.1 h) ∈ group g :=
    (levi_undo h v z).mp hx
  refine ⟨(h, ⟨(v, z / correction m g.1 h), hz⟩), ?_⟩
  change (h, v, z / correction m g.1 h * correction m g.1 h) = (h, v, z)
  rw [div_mul_cancel]

end BMSZ.TypeA.Induction.Hermitian
