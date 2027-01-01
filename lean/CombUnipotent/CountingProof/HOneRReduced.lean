import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneRWord
import CombUnipotent.CountingProof.HOneReduced

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Reduced right products agree and act by the inverse index on the unit vector. -/
theorem right_reduced_multiplication {l k : List B} (hl : cs.IsReduced l) (hk : cs.IsReduced k)
    (he : cs.wordProd l = cs.wordProd k) :
    OAI.KLInvariance.Hecke.rightWord cs parameter l =
      OAI.KLInvariance.Hecke.rightWord cs parameter k ∧
    OAI.KLInvariance.Hecke.rightWord cs parameter l (standard 1) = standard (cs.wordProd l)⁻¹ := by
  constructor
  · apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (invertIndex W).surjective x
    rw [← invertIndex_leftWord (cs := cs) l v,
      ← invertIndex_leftWord (cs := cs) k v,
      (reduced_multiplication (cs := cs) hl hk he).1]
  · simpa [standard] using
      (OAI.KLInvariance.Hecke.rightWord_one (cs := cs) parameter (ω := l) hl)

end BMSZ.Counting.Hecke
