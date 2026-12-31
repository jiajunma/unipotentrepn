import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockCompose
import CombUnipotent.Unitary.WittBlockSeparate

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The pairing determines the adjoint product. -/
theorem witt_product (he : ∀ x y : OuterVec m, dualValue (A *ᵥ x) (C *ᵥ y) = dualValue x y) : Aᴴ * C = 1 := by
  apply Matrix.mulVec_injective
  funext y
  rw [Matrix.one_mulVec]
  apply witt_separate
  intro x
  rw [← witt_compose A C x y]
  exact he x y

end BMSZ.TypeA.Induction.Hermitian
