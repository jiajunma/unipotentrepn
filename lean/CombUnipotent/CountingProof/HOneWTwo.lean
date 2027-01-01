import CombUnipotent.CountingProof.HeckeCells
import CombUnipotent.CountingProof.HOneWMul
import CombUnipotent.CountingProof.HOneWSquare

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Translating both sign indices. -/
theorem complexSign_translate (b i x : W) : complexSign cs (b * i) * complexSign cs (b * x) = complexSign cs i * complexSign cs x := by
  rw [complexSign_mul cs b i, complexSign_mul cs b x, mul_mul_mul_comm,
    complexSign_square cs b, one_mul]

end BMSZ.Counting.Hecke
