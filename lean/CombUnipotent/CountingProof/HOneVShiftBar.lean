import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVAct
import CombUnipotent.CountingProof.HOneBarAdd
import CombUnipotent.CountingProof.HOneBarLeft
import CombUnipotent.CountingProof.HOneBarScale

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Commutation of the shifted action with bar. -/
theorem bar_shifted (i : B) (f : Regular W) : bar cs (shifted cs i f) = shifted cs i (bar cs f) := by
  rw [shifted_apply cs i f, bar_add cs, bar_left cs i f, bar_smul cs,
    LaurentPolynomial.invert_T, shifted_apply cs i (bar cs f)]
  change
    (OAI.KLInvariance.Hecke.left cs parameter i (bar cs f) -
        parameter • bar cs f) + LaurentPolynomial.T (-1) • bar cs f =
      actLeft cs i (bar cs f) + LaurentPolynomial.T 1 • bar cs f
  simp only [actLeft, parameter]
  rw [sub_smul]
  abel

end BMSZ.Counting.Hecke
