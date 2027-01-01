import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVCorrConst
import CombUnipotent.CountingProof.HOneVCorrNeg

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- All nonpositive coefficients of a correction sum. -/
theorem correction_nonpositive (i : B) (x : W) (f : Regular W) (F : W → Regular W) (hF : ∀ z ∈ descentSet cs i x, IsColumn cs z (F z)) (w : W) (n : ℤ) (hn : n ≤ 0) : (correction cs i x f F w).coeff n = if w ∈ descentSet cs i x then (if n = 0 then (f w).coeff 1 else 0) else 0 := by
  by_cases h : n = 0
  · subst n
    rw [correction_constant cs i x f F hF w]
    simp
  · have hn' : n < 0 := by omega
    rw [correction_negative cs i x f F hF w n hn']
    simp [h]

end BMSZ.Counting.Hecke
