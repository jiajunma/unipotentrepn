import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFLeftColumn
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

/-- The comparison intertwines all left simple actions. -/
theorem transport_left (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (i : B) (v : Regular W) :
    transport e (actLeft cs i v) = actLeft cs' (f i) (transport e v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single w c =>
      have h : (Finsupp.single w c : Regular W) = c • standard w := by
        simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single]
      rw [h]
      simp only [map_smul]
      rw [transport_left_standard cs cs' e f hs i w, transport_standard e w]

end BMSZ.Counting.Hecke
