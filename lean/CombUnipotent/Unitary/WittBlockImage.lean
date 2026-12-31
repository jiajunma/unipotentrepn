import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockIdentification
import CombUnipotent.Unitary.LeviPhaseImage

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Every residual group point acts by an isometry with the correct sheet. -/
theorem witt_image (h : (Outer m)ˣ) (y : group g) :
    BlockPoint g h.val y.val.1.val (h⁻¹).valᴴ (y.val.2 * correction m g.1 h) := by
  rw [witt_identification]
  refine ⟨rfl, ?_⟩
  simpa only [assemble] using levi_image (g := g) (h, y)

end BMSZ.TypeA.Induction.Hermitian
