import CombUnipotent.LeviExtension.EffectiveEntry

/-! # Specialization values of the total matrix and parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {Ω X : Type} [Field Ω] [Algebra ℂ Ω] [AddCommGroup X] [Module ℂ X]

/-- Read the parameter and the matrix in the same order as the operators. -/
def totalValue (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω) : Option (Dual ℂ X) → Ω
  | none => c₀
  | some l => read l u₀

end BMSZ.Theory.LeviExtension.Effective
