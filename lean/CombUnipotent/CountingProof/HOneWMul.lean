import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWMod

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The complex length sign is multiplicative. -/
theorem complexSign_mul (x y : W) : complexSign cs (x * y) = complexSign cs x * complexSign cs y := by
  unfold complexSign
  rw [← pow_add, parity_exponent (cs.length (x * y)),
    parity_exponent (cs.length x + cs.length y), cs.length_mul_mod_two x y]

end BMSZ.Counting.Hecke
