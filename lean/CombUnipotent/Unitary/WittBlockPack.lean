import CombUnipotent.Unitary.WittForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The three-coordinate vector has its expected matrix action. -/
theorem witt_pack (A : Outer m) (B : Sq g) (C : Outer m) (x : WittVec m g) :
    triple g A B C *ᵥ pack g x = pack g (wittAction g A B C x) := by
  funext i
  rcases i with i | i
  · simp [triple, pack, wittAction, Matrix.fromBlocks_mulVec]
  · rcases i with i | i
    · simp [triple, pack, wittAction, Matrix.fromBlocks_mulVec]
    · simp [triple, pack, wittAction, Matrix.fromBlocks_mulVec]

end BMSZ.TypeA.Induction.Hermitian
