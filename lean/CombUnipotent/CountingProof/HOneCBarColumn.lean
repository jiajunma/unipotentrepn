import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneCStandard
import CombUnipotent.CountingProof.HOneCLeftInv

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Coefficient inversion exchanges the inverse columns. -/
theorem invertCoeffs_barBasis (w : W) :
    invertCoeffs (OAI.KLInvariance.Hecke.barBasis cs parameter w) =
      OAI.KLInvariance.Hecke.barBasis cs (-parameter) w := by
  have aux : ∀ (l : List B), cs.IsReduced l →
      invertCoeffs (OAI.KLInvariance.Hecke.barBasis cs parameter (cs.wordProd l)) =
        OAI.KLInvariance.Hecke.barBasis cs (-parameter) (cs.wordProd l) := by
    intro l
    induction l with
    | nil =>
        intro h
        rw [cs.wordProd_nil]
        simp only [OAI.KLInvariance.Hecke.barBasis_one]
        simpa [standard] using (invertCoeffs_standard (1 : W))
    | cons i l ih =>
        intro h
        have htail : cs.IsReduced l := by
          simpa using h.drop 1
        have hlen : cs.length (cs.wordProd l) = l.length := htail.eq
        have hEq := h.eq
        rw [cs.wordProd_cons, List.length_cons] at hEq
        have hasc : cs.length (cs.wordProd l) < cs.length (cs.simple i * cs.wordProd l) := by
          omega
        rw [cs.wordProd_cons]
        rw [OAI.KLInvariance.Hecke.barBasis_simple_mul_ascent cs parameter i (cs.wordProd l) hasc]
        rw [OAI.KLInvariance.Hecke.barBasis_simple_mul_ascent cs (-parameter) i (cs.wordProd l) hasc]
        rw [invertCoeffs_leftInv]
        rw [ih htail]
  obtain ⟨l, hl, hw⟩ := cs.exists_isReduced w
  rw [hw]
  exact aux l hl

end BMSZ.Counting.Hecke
