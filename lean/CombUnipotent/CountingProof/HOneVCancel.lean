import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVRaised
import CombUnipotent.CountingProof.HOneVCorrLow

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Strict powers after correction. -/
theorem correction_cancels (i : B) (x : W) (f : Regular W) (F : W → Regular W) (hF : ∀ z ∈ descentSet cs i x, IsColumn cs z (F z)) (hf : IsColumn cs x f) (hx : cs.length x < cs.length (cs.simple i * x)) (z : W) (hz : z ≠ cs.simple i * x) : StrictPowers ((shifted cs i f - correction cs i x f F) z) := by
  intro n hn
  simp only [Finsupp.sub_apply, AddMonoidAlgebra.coeff_sub]
  rw [shifted_nonpositive cs i hf hx z hz n hn,
    correction_nonpositive cs i x f F hF z n hn]
  exact sub_self _

end BMSZ.Counting.Hecke
