import CombUnipotent.LeviExtension.EffectiveTarget

/-! # Coefficients of the total entry and parameter equations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- The parameter has index `none`. The other indices run over all linear
coordinates of the total matrix. The inverse parameter is already in the algebra. -/
def totalCoefficient (u : G → S ⊗[ℂ] X) (c d : S) :
    Option (Dual ℂ X) → target u c d
  | none => ⟨_, first_mem u c d⟩
  | some l => ⟨_, inside_target u c d l⟩

end BMSZ.Theory.LeviExtension.Effective
