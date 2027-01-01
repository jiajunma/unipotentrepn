import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDFormula
import CombUnipotent.CountingProof.HOneDTranslate

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Reindex the signed sum by the longest element. -/
theorem inversion_translated [Fintype W] {b : W} (hb : cs.IsLongest b) (y u : W) :
    (∑ x : W, lengthSign cs (b * x) * canonical cs y x * canonical cs (b * u) (b * x)) =
      if y = u then lengthSign cs (b * u) else 0 := by
  have h := canonical_inversion cs hb y (b * u)
  have hs := Equiv.sum_comp (Equiv.mulLeft b) (fun x : W =>
    lengthSign cs (b * x) * canonical cs y x *
      canonical cs (b * u) (b * x))
  rw [← hs]
  change (∑ w : W, lengthSign cs (b * (b * w)) * canonical cs y (b * w) *
      canonical cs (b * u) (b * (b * w))) =
    (if y = u then lengthSign cs (b * u) else 0)
  simpa only [longest_twice cs hb] using h

end BMSZ.Counting.Hecke
