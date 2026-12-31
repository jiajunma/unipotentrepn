import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockIdentification
import CombUnipotent.Unitary.LeviPhaseExact

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Witt block points have unique outer and covered residual coordinates. -/
theorem witt_exact (h : (Outer m)ˣ) (v : (Sq g)ˣ) (C : Outer m) (z : ℂˣ) :
    BlockPoint g h.val v.val C z ↔ C = (h⁻¹).valᴴ ∧ (∃! y, assemble m g y = (h, v, z)) := by
  rw [witt_identification, levi_exact]

end BMSZ.TypeA.Induction.Hermitian
