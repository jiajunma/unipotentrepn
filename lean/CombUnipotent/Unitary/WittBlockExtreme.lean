import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockLeftZero

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The opposite spaces are exactly in duality under every block isometry. -/
theorem witt_extreme (hp : Preserves g A B C) :
    ∀ x y : OuterVec m, dualValue (A *ᵥ x) (C *ᵥ y) = dualValue x y := by
  intro x y
  have h := hp (x, 0, 0) (0, 0, y)
  simpa [wittValue, wittAction, Q, Matrix.mulVec_zero, witt_left_zero] using h

end BMSZ.TypeA.Induction.Hermitian
