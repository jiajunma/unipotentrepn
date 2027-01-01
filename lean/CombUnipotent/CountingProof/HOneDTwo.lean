import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDSquare
import CombUnipotent.CountingProof.HOneDLongest

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Two complementary signs. -/
theorem lengthSign_translate {b : W} (hb : cs.IsLongest b) (x u : W) :
    lengthSign cs (b * u) * lengthSign cs (b * x) = lengthSign cs u * lengthSign cs x := by
  have hmul (a : W) : lengthSign cs (b * a) = lengthSign cs b * lengthSign cs a := by
    rw [← lengthSign_longest cs hb a, mul_assoc, lengthSign_square cs a, mul_one]
  rw [hmul u, hmul x, mul_mul_mul_comm, lengthSign_square cs b, one_mul]

end BMSZ.Counting.Hecke
