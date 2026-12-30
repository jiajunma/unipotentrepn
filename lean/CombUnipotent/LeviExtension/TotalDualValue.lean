import CombUnipotent.LeviExtension.TotalCoefficient

/-! # The some coefficient evaluates by reading l at u g -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- The some coefficient evaluates by reading l at u g. -/
theorem total_dual_value (l : Dual ℂ X) (g : G) :
    ((totalCoefficient u c d (some l) : target u c d) : G → S) g = read l (u g) := by
  rfl

end BMSZ.Theory.LeviExtension.Effective
