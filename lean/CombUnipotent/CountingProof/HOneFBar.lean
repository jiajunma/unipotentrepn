import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFVector
import CombUnipotent.CountingProof.HOneFBarColumn
import CombUnipotent.CountingProof.HOneBarColumn
import CombUnipotent.CountingProof.HOneBarAdd
import CombUnipotent.CountingProof.HOneBarScale
import CombUnipotent.CountingProof.HOneBarZero

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The two semilinear bars agree under the F3 identification. -/
theorem transport_bar (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (v : Regular W) :
    transport e (bar cs v) = bar cs' (transport e v) := by
  induction v using Finsupp.induction_linear with
  | zero =>
      simp only [bar_zero, map_zero]
  | add u v hu hv =>
      simp only [bar_add, map_add, hu, hv]
  | single w c =>
      have hsingle : Finsupp.single w c = c • (standard w : Regular W) := by
        simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single]
      rw [hsingle]
      simp only [bar_smul, map_smul, bar_standard, transport_standard]
      rw [transport_barBasis (cs := cs) (cs' := cs') e f hs w]

end BMSZ.Counting.Hecke
