import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockCross
import CombUnipotent.Unitary.WittBlockReciprocal

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The two tests imply isometry on arbitrary vectors. -/
theorem witt_sufficient (hB : Unitary g B) (hC : Aᴴ * C = 1) :
    Preserves g A B C := by
  intro x y
  have hB' : Q g (B *ᵥ x.2.1) (B *ᵥ y.2.1) = Q g x.2.1 y.2.1 := hB _ _
  simp only [wittValue, wittAction]
  rw [witt_cross hC, witt_cross (witt_reciprocal hC), hB']

end BMSZ.TypeA.Induction.Hermitian
