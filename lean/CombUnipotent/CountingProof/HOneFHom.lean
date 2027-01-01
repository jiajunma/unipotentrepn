import CombUnipotent.CountingProof.HeckeCellCharacter
import CombUnipotent.CountingProof.HOneQSignOne
import CombUnipotent.CountingProof.HOneWMul

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Length parity gives the complex sign homomorphism. -/
theorem sign_hom_exists : ∃ χ : W →* ℂ, ∀ g, χ g = complexSign cs g := by
  exact ⟨{ toFun := complexSign cs, map_one' := complexSign_one cs, map_mul' := complexSign_mul cs }, fun g => rfl⟩

end BMSZ.Counting.Hecke
