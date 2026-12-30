import CombUnipotent.LeviExtension.LaurentShift

/-! # The action of the inverse parameter on finite Laurent sums -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- The action of the inverse parameter on finite Laurent sums. -/
def laurentLeftShift (Ω U : Type) [Field Ω] [AddCommGroup U] [Module Ω U] :
    End Ω (ℤ →₀ U) :=
  Finsupp.lmapDomain U Ω (fun i : ℤ ↦ i - 1)

end BMSZ.Theory.LeviExtension.Effective
