import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockCompose

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The adjoint equation suffices to preserve the extreme pairing. -/
theorem witt_cross (h : Aᴴ * C = 1) :
    ∀ x y : OuterVec m, dualValue (A *ᵥ x) (C *ᵥ y) = dualValue x y := by
  intro x y
  rw [witt_compose A C x y, h, Matrix.one_mulVec]

end BMSZ.TypeA.Induction.Hermitian
