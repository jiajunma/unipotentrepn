import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockOnto
import CombUnipotent.Unitary.WittBlockPack

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The ambient block action is multiplicative before imposing its form equations. -/
theorem witt_multiply (A : Outer m) (B : Sq g) (C : Outer m) (D : Outer m) (E : Sq g) (F : Outer m) :
    triple g A B C * triple g D E F = triple g (A * D) (B * E) (C * F) := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x, hx⟩ := witt_onto (m := m) (g := g) v
  rw [← hx]
  rw [← Matrix.mulVec_mulVec, witt_pack, witt_pack, witt_pack]
  apply congrArg (pack g)
  simp only [wittAction, Matrix.mulVec_mulVec]

end BMSZ.TypeA.Induction.Hermitian
