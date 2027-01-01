import CombUnipotent.KazhdanLusztig.CanonicalKL
import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFIff
import CombUnipotent.CountingProof.HOneKRank

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance Polynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Strict degree bound for the pulled back P family. -/
theorem pull_P_degree (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (F : PolynomialFamilies W')
    (hF : NormalizedKL cs' F) (x y : W) (h : BruhatLE cs x y) (hne : x ≠ y) :
    2 * ((pullFamilies e F).2 x y).natDegree < rankDifference cs x y := by
  have hP := hF.P_degree (e x) (e y)
    ((transport_bruhat_iff cs cs' e f hs x y).mpr h)
    (fun hxy => hne (e.injective hxy))
  rw [transport_rank cs cs' e f hs x y] at hP
  exact hP

end BMSZ.Counting.Hecke
