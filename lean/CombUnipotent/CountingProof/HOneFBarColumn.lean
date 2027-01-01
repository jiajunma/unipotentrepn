import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFLength
import CombUnipotent.CountingProof.HOneFLeftInv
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

/-- Identification of inverse columns under the isomorphism. -/
theorem transport_barBasis (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (w : W) :
    transport e (OAI.KLInvariance.Hecke.barBasis cs parameter w) =
      OAI.KLInvariance.Hecke.barBasis cs' parameter (e w) := by
  obtain ⟨l, hl, hw⟩ := cs.exists_isReduced w
  subst w
  have aux : ∀ l : List B, cs.IsReduced l →
      transport e (OAI.KLInvariance.Hecke.barBasis cs parameter (cs.wordProd l)) =
        OAI.KLInvariance.Hecke.barBasis cs' parameter (e (cs.wordProd l)) := by
    intro l
    induction l with
    | nil =>
        intro _
        simpa [cs.wordProd_nil, standard, map_one,
          OAI.KLInvariance.Hecke.barBasis_one] using
          (transport_standard e (1 : W))
    | cons i l ih =>
        intro hred
        have htail : cs.IsReduced l := by
          simpa using hred.drop 1
        have hasc : cs.length (cs.wordProd l) <
            cs.length (cs.simple i * cs.wordProd l) := by
          have h₁ := hred.eq
          have h₂ := htail.eq
          rw [cs.wordProd_cons, List.length_cons] at h₁
          omega
        have hemul : e (cs.simple i * cs.wordProd l) =
            cs'.simple (f i) * e (cs.wordProd l) := by
          rw [map_mul, hs i]
        have hasc' : cs'.length (e (cs.wordProd l)) <
            cs'.length (cs'.simple (f i) * e (cs.wordProd l)) := by
          rw [← hemul, transport_length cs cs' e f hs (cs.wordProd l),
            transport_length cs cs' e f hs (cs.simple i * cs.wordProd l)]
          exact hasc
        rw [cs.wordProd_cons, map_mul, hs i]
        rw [OAI.KLInvariance.Hecke.barBasis_simple_mul_ascent cs parameter i
              (cs.wordProd l) hasc,
            OAI.KLInvariance.Hecke.barBasis_simple_mul_ascent cs' parameter (f i)
              (e (cs.wordProd l)) hasc']
        rw [transport_leftInv cs cs' e f hs i, ih htail]
  exact aux l hl

end BMSZ.Counting.Hecke
