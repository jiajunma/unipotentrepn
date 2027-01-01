import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneDBarStep
import CombUnipotent.CountingProof.HOneDZero
import CombUnipotent.CountingProof.HOneDUnit
import CombUnipotent.CountingProof.HOneDTop
import CombUnipotent.CountingProof.HOneDRAdd
import CombUnipotent.CountingProof.HOneDRSmul
import CombUnipotent.CountingProof.HOneBarZero
import CombUnipotent.CountingProof.HOneBarOne
import CombUnipotent.CountingProof.HOneBarAdd
import CombUnipotent.CountingProof.HOneBarScale
import CombUnipotent.CountingProof.HOnePInduct

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Bar on both entries of the signed form. -/
theorem signed_bar [Fintype W] {b : W} (hb : cs.IsLongest b) (f g : Regular W) : signedPair cs b (bar cs f) (bar cs g) = LaurentPolynomial.invert (signedPair cs b f g) := by
  have h : ∀ g f : Regular W,
      signedPair cs b (bar cs f) (bar cs g) =
        LaurentPolynomial.invert (signedPair cs b f g) := by
    intro g
    refine regular_induction cs
      (P := fun g => ∀ f : Regular W,
        signedPair cs b (bar cs f) (bar cs g) =
          LaurentPolynomial.invert (signedPair cs b f g)) ?_ ?_ ?_ ?_ ?_ g
    · intro f
      rw [bar_zero cs, signedPair_zero cs, signedPair_zero cs, map_zero]
    · intro f
      rw [bar_one cs, signedPair_unit cs, signedPair_unit cs]
      exact bar_longest cs hb f
    · intro g₁ g₂ ih₁ ih₂ f
      rw [bar_add cs, signedPair_add_right cs, signedPair_add_right cs, ih₁, ih₂, map_add]
    · intro c g' ih f
      rw [bar_smul cs, signedPair_smul_right cs, signedPair_smul_right cs, ih, map_mul]
    · intro i g' ih f
      exact signed_bar_step cs hb i g' ih f
  exact h g f

end BMSZ.Counting.Hecke
