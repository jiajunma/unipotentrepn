import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockIdentification
import CombUnipotent.Unitary.LeviPhaseSheets

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The covered identity retains exactly the two residual sheets. -/
theorem witt_identity (m : ℕ) (hg : g.1 = true) (z : ℂˣ) :
    BlockPoint g (1 : Outer m) 1 1 z ↔ z.val = 1 ∨ z.val = -1 := by
  have hId := witt_identification (m := m) (g := g)
    (1 : (Outer m)ˣ) (1 : (Sq g)ˣ) (1 : Outer m) z
  have hId' : BlockPoint g (1 : Outer m) (1 : Sq g) (1 : Outer m) z ↔
      InLevi m g (1, 1, z) := by
    simpa using hId
  exact hId'.trans (levi_sheets (m := m) (g := g) hg z)

end BMSZ.TypeA.Induction.Hermitian
