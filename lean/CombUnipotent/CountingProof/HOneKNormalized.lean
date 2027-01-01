import CombUnipotent.KazhdanLusztig.CanonicalKL
import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneKR
import CombUnipotent.CountingProof.HOneKDegree
import CombUnipotent.CountingProof.HOneKSum
import CombUnipotent.CountingProof.HOneFIff

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance Polynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Reindexing preserves every normalization condition. -/
theorem pull_normalized (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (F : PolynomialFamilies W')
    (hF : NormalizedKL cs' F) : NormalizedKL cs (pullFamilies e F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact hF.R_diagonal (e x)
  · intro x y hxy
    apply hF.R_zero (e x) (e y)
    intro h
    exact hxy ((transport_bruhat_iff cs cs' e f hs x y).mp h)
  · intro x y i hy
    exact pull_R_recursion cs cs' e f hs F hF x y i hy
  · intro x
    exact hF.P_diagonal (e x)
  · intro x y hxy
    apply hF.P_zero (e x) (e y)
    intro h
    exact hxy ((transport_bruhat_iff cs cs' e f hs x y).mp h)
  · intro x y h hne
    exact pull_P_degree cs cs' e f hs F hF x y h hne
  · intro x y h
    exact pull_reciprocity cs cs' e f hs F hF x y h

end BMSZ.Counting.Hecke
