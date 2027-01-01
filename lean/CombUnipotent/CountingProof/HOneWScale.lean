import CombUnipotent.CountingProof.HeckeCellBasis
import CombUnipotent.CountingProof.HOneWMul
import CombUnipotent.CountingProof.HOneWInv
import CombUnipotent.CountingProof.HOneWSquare

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The scalar identity in the change of indices. -/
theorem entry_sign_product (p : W × W) (i j x : W) :
    complexSign cs i * complexSign cs (p.1⁻¹ * x * p.2) =
      (complexSign cs i * complexSign cs j * complexSign cs p.1 * complexSign cs p.2) *
        (complexSign cs j * complexSign cs x) := by
  have hmul1 :
      complexSign cs (p.1⁻¹ * x * p.2) =
        complexSign cs p.1 * complexSign cs x * complexSign cs p.2 := by
    rw [complexSign_mul cs, complexSign_mul cs, complexSign_inv cs]
  rw [hmul1]
  calc
    _ = (complexSign cs i *
          (complexSign cs p.1 * complexSign cs x * complexSign cs p.2)) *
          (complexSign cs j * complexSign cs j) := by
      rw [complexSign_square cs j, mul_one]
    _ = (complexSign cs i * complexSign cs j * complexSign cs p.1 *
          complexSign cs p.2) *
          (complexSign cs j * complexSign cs x) := by
      ring

end BMSZ.Counting.Hecke
