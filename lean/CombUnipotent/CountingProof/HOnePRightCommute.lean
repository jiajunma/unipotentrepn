import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A basis multiplier commutes with every simple right operator. -/
theorem standard_commute_right (w : W) (i : B) :
    Commute (product cs (standard w)) (actRight cs i) := by
  obtain ⟨l, hl, rfl⟩ := cs.exists_isReduced w
  rw [product_standard, OAI.KLInvariance.Hecke.standardUnit_word cs parameter hl,
    OAI.KLInvariance.Hecke.wordUnit_val]
  exact OAI.KLInvariance.Hecke.leftWord_commute_right cs parameter l i

end BMSZ.Counting.Hecke
