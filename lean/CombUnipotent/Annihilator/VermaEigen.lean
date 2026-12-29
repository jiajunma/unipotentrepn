import CombUnipotent.Annihilator.LowerFromBasis
import CombUnipotent.Annihilator.EigenBasis
import CombUnipotent.Annihilator.Characters

/-! # Weights of an ordinary Verma basis -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

theorem of_words {M : Fibre D.U} {v : M.V} {ν : B.Weight}
    (h : R.relations ν ≤ PBW.relations M v) (b : R.WordBasis M v) :
    ∃ e : Basis R.Exponents ℂ M.V,
      B.EigenBasis (M := M) e (fun m ↦ ν - R.rho - R.total m) := by
  obtain ⟨e,he⟩ := b
  refine ⟨e,fun m ↦ ?_⟩
  obtain ⟨l,rfl,hl⟩ := he m
  rw [hl]
  exact R.weight_word h l

end Flag.Roots

namespace Standards
variable {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem eigenbasis [A : BMSZ.LocalAssumptions.OrdinaryBasis R] (ν : B.Weight) :
    ∃ e : Basis R.Exponents ℂ (Z.obj ν).V,
      B.EigenBasis (M := Z.obj ν) e (fun m ↦ ν-R.rho-R.total m) :=
  R.of_words (Z.kernel ν).symm.le (A.monomials ν _ _ (Z.kernel ν) (Z.cyclic ν))

end Standards
end BMSZ.Counting.Continuation.AV
