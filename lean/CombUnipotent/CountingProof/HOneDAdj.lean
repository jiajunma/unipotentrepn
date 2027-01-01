import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDLRow
import CombUnipotent.CountingProof.HOneDRRow
import CombUnipotent.CountingProof.HOneDOff
import CombUnipotent.CountingProof.HOneDDiag

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The signed adjoint formula for a simple factor. -/
theorem signed_adjoint [Fintype W] {b : W} (hb : cs.IsLongest b) (i : B) (f g : Regular W) : signedPair cs b (actLeft cs i f) g + signedPair cs b f (actLeft cs i g) = parameter * signedPair cs b f g := by
  rw [signed_left_row, signed_right_row, signed_off_diagonal]
  calc
    _ = (∑ z : W, lengthSign cs z *
          (if cs.length (cs.simple i * (z * b)) < cs.length (z * b)
            then parameter * f (z * b) else 0) * g z) +
        ∑ z : W, lengthSign cs z * f (z * b) *
          (if cs.length (cs.simple i * z) < cs.length z
            then parameter * g z else 0) := by abel
    _ = ∑ z : W, (lengthSign cs z *
          (if cs.length (cs.simple i * (z * b)) < cs.length (z * b)
            then parameter * f (z * b) else 0) * g z +
        lengthSign cs z * f (z * b) *
          (if cs.length (cs.simple i * z) < cs.length z
            then parameter * g z else 0)) := by
      rw [← Finset.sum_add_distrib]
    _ = parameter * signedPair cs b f g := by
      rw [signedPair, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      exact signed_diagonal cs hb i z (f (z * b)) (g z)

end BMSZ.Counting.Hecke
