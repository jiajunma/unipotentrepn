import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFRightColumn
import CombUnipotent.CountingProof.HOneFVector

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The comparison intertwines all right simple actions. -/
theorem transport_right (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (i : B) (v : Regular W) :
    transport e (actRight cs i v) = actRight cs' (f i) (transport e v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      simpa only [map_add, hx, hy]
  | single w c =>
      have h : (Finsupp.single w c : Regular W) = c • standard w := by
        classical
        ext w'
        by_cases hww : w = w'
        · subst w'
          simp [standard, OAI.KLInvariance.Hecke.basis, smul_eq_mul]
        · simp [standard, OAI.KLInvariance.Hecke.basis, hww, Ne.symm hww,
            smul_eq_mul]
      rw [h]
      simp only [map_smul]
      rw [transport_right_standard (cs := cs) (cs' := cs') e f hs i w,
        transport_standard e w]

end BMSZ.Counting.Hecke
